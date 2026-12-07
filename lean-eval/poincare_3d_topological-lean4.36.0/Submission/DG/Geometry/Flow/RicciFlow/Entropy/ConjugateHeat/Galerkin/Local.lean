-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/FiniteSpan.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/ExactFormula.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/TimeDependence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Subsequence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Strong.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Classical.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Span.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Local.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Measurability
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.TimeDependence
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.Compatibility
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.SobolevBound
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.TimeDependence
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Potential.Basic
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeDependentApplication
import Submission.DG.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTrace
import Submission.DG.Analysis.Spectral.Intrinsic.GalerkinCompactness
import Submission.DG.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Energy
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.ODE.Existence.ForwardVariationalFromZero
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
import Submission.DG.Analysis.Calculus.TimeJet.Matching
import Submission.DG.Analysis.Integration.Measure.Family.Continuity
import Submission.DG.Analysis.Integration.Measure.Family.LocalVariation
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.LaplacianDifferenceCore
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ScalarPath
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Regularity.SeriesContinuity
import Submission.DG.Geometry.Connection.ChartBridge.Metric.InverseGram
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.HeatPotential.Weak
import Submission.DG.Geometry.Operator.Gradient.NormSquaredTime
import Submission.DG.Analysis.Spectral.Scalar.WeylBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/FiniteSpan.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lapA20_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, 0 < h → h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ContinuousOn
            (fun s : Real ↦ lapDiffA20 (I := I) (M := M) g_fam T s)
            (Set.Icc (0 : Real) h) ∧
          ∃ C2 : NNReal,
            (∀ s ∈ Set.Icc (0 : Real) h,
              ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ (C2 : Real)) ∧
            ∀ s ∈ Set.Icc (0 : Real) h,
              ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
                tensorHsZeroEquivL2 (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator
                      (I := I) (M := M) (g_fam (T : Real)) 0 0)
                    (lapDiffA20 (I := I) (M := M) g_fam T s v.1) =
                  lapDiffCore (I := I) (M := M) (g_fam (T : Real))
                    (g_fam ((T : Real) - s)) v := by
  classical
  let d : Real := Module.finrank Real E
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  let ε : Real := 1 / (2 * d)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  obtain ⟨ρ₀, hρ₀, hmetric⟩ :=
    CheegerGromovCompactness.metric_c1_span (I := I) g_fam hG hab hε
  let ρ : Real := min 1 ρ₀
  have hρ : 0 < ρ := lt_min zero_lt_one hρ₀
  have hρone : ρ ≤ 1 := min_le_left _ _
  have hρle : ρ ≤ ρ₀ := min_le_right _ _
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorL2 0 0 (g_fam (T : Real))) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hvar (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      (T : Real) - s ∈ Set.Icc a b := by
    constructor <;> linarith [hs.1, hs.2, hT.1, hT.2]
  have hdist (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      |((T : Real) - s) - (T : Real)| ≤ ρ₀ := by
    rw [show ((T : Real) - s) - (T : Real) = -s by ring, abs_neg,
      abs_of_nonneg hs.1]
    exact hs.2.trans (hhρ.trans hρle)
  have hmod (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
          (g_fam ((T : Real) - s))
          (g_fam (T : Real)) (g_fam (T : Real)) ≤ ε :=
    hmetric (T : Real) hT (T - s) (hvar s hs) (hdist s hs)
  have hsmall (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s))
            (g_fam (T : Real)) (g_fam (T : Real)) ≤
        (1 / 2 : Real) := by
    calc
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s))
            (g_fam (T : Real)) (g_fam (T : Real)) ≤
          d * ε := by
            simpa only [d] using mul_le_mul_of_nonneg_left (hmod s hs) hd.le
      _ = 1 / 2 := by
        dsimp only [ε]
        field_simp [ne_of_gt hd]
  have hreg : ∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular := by
    intro s hs
    exact hab (hvar s hs)
  have hA2cont : ContinuousOn
      (fun s : Real ↦ lapDiffA2 (I := I) (M := M) g_fam T s)
      (Set.Icc (0 : Real) h) :=
    lapDiffA2_cont (I := I) (M := M) g_fam hG T hreg hsmall
  have hA20cont : ContinuousOn
      (fun s : Real ↦ lapDiffA20 (I := I) (M := M) g_fam T s)
      (Set.Icc (0 : Real) h) :=
    lapDiffA20_cont_of (I := I) (M := M) g_fam T hA2cont
  have hnorm : ContinuousOn
      (fun s : Real ↦ ‖lapDiffA20 (I := I) (M := M) g_fam T s‖)
      (Set.Icc (0 : Real) h) :=
    continuous_norm.comp_continuousOn hA20cont
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let C2 : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hbound : ∀ s ∈ Set.Icc (0 : Real) h,
      ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ (C2 : Real) := by
    intro s hs
    change ‖lapDiffA20 (I := I) (M := M) g_fam T s‖ ≤ max C 0
    exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hcore : ∀ s ∈ Set.Icc (0 : Real) h,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v := by
    intro s hs v
    rw [lapDiffA20_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa only [lapDiffA2] using
      lapDiffOp_apply_scalarH2Core (I := I) (M := M)
        (g_fam (T : Real)) (g_fam ((T : Real) - s)) v (hsmall s hs)
  exact ⟨hreg, hA20cont, C2, hbound, hcore⟩

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/MetricLaplacianDifference/FiniteSpan.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/ExactFormula.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem lapHs_norm_on
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) tau,
        ‖lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
          (g_fam ((T : ℝ) - s)) m‖ ≤ C := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc (0 : ℝ) tau
  let Φ₂ : ℝ → SmoothCcTensor q 2 0 := fun s =>
    scalarTraceCoeff (I := I) q (g_fam ((T : ℝ) - s))
  let Φ₁ : ℝ → SmoothCcTensor q 1 0 := fun s =>
    connTraceCoeff (I := I) q (g_fam ((T : ℝ) - s))
  have hback : K ⊆ {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s (by simpa only [K] using hs)
  obtain ⟨B₂, hB₂, hΦ₂⟩ :=
    joint_jet_bdd (I := I) (M := M) q 2 0 Φ₂
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₂, K] using
          scalarTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback)
  obtain ⟨B₁, hB₁, hΦ₁⟩ :=
    joint_jet_bdd (I := I) (M := M) q 1 0 Φ₁
      (S := K) (K := K) isCompact_Icc Set.Subset.rfl
      (by
        simpa only [Φ₁, K] using
          connTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback)
  intro m
  obtain ⟨A₂, hA₂, hApp₂⟩ := appHs_uniform (I := I) (M := M) q 2 0 m
  obtain ⟨A₁, hA₁, hApp₁⟩ := appHs_uniform (I := I) (M := M) q 1 0 m
  let C₂ : ℝ := A₂ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₂ i)
  let C₁ : ℝ := A₁ * Real.sqrt (∑ i ∈ Finset.range (m + 1), B₁ i)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let C : ℝ := C₂ * ‖D₂‖ + C₁ * ‖D₁‖
  have hC₂ : 0 ≤ C₂ := mul_nonneg hA₂ (Real.sqrt_nonneg _)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hA₁ (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg hC₂ (norm_nonneg D₂))
      (mul_nonneg hC₁ (norm_nonneg D₁))
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hsK : s ∈ K := by simpa only [K] using hs
  have h₂ : ‖appHs q 2 0 m (Φ₂ s)‖ ≤ C₂ := by
    simpa only [C₂] using hApp₂ (Φ₂ s) B₂
      (fun i _hi => hB₂ i) (fun i _hi x => hΦ₂ i s hsK x)
  have h₁ : ‖appHs q 1 0 m (Φ₁ s)‖ ≤ C₁ := by
    simpa only [C₁] using hApp₁ (Φ₁ s) B₁
      (fun i _hi => hB₁ i) (fun i _hi x => hΦ₁ i s hsK x)
  rw [lapHs_eq (I := I) (M := M)]
  calc
    ‖(appHs q 2 0 m (scalarTraceCoeff (I := I) q
          (g_fam ((T : ℝ) - s)))).comp D₂ -
        (appHs q 1 0 m (connTraceCoeff (I := I) q
          (g_fam ((T : ℝ) - s)))).comp D₁‖ ≤
        ‖(appHs q 2 0 m (Φ₂ s)).comp D₂‖ +
          ‖(appHs q 1 0 m (Φ₁ s)).comp D₁‖ := by
            simpa only [Φ₂, Φ₁] using norm_sub_le
              ((appHs q 2 0 m (Φ₂ s)).comp D₂)
              ((appHs q 1 0 m (Φ₁ s)).comp D₁)
    _ ≤ (C₂ * ‖D₂‖) + (C₁ * ‖D₁‖) := by
      apply add_le_add
      · exact ((appHs q 2 0 m (Φ₂ s)).opNorm_comp_le D₂).trans
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg D₂))
      · exact ((appHs q 1 0 m (Φ₁ s)).opNorm_comp_le D₁).trans
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg D₁))
    _ = C := rfl

theorem lapHs_A20_on
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (T : D.RegularTime) {tau : ℝ}
    (hcore : ∀ s ∈ Set.Icc (0 : ℝ) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : ℝ)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : ℝ)) 0 0)
            (lapDiffA20 (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) v) :
    ∀ s ∈ Set.Icc (0 : ℝ) tau,
      ∀ u : TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0 2,
        TensorHs.castEquiv (I := I) (M := M)
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by norm_num : ((0 : ℕ) : ℝ) = 0)
            (lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) 0
              (TensorHs.castEquiv (I := I) (M := M)
                (g := g_fam (T : ℝ)) (r := 0) (s := 0)
                (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2) u)) =
          lapDiffA20 (I := I) (M := M) g_fam T s u := by
  classical
  intro s hs u
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let h : SmoothRiemannianMetric I M := g_fam ((T : ℝ) - s)
  let J : TensorHs (I := I) (M := M) q 0 0 2 →L[ℝ]
      TensorHs (I := I) (M := M) q 0 0 (((0 : ℕ) : ℝ) + 2) :=
    (TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : (2 : ℝ) = ((0 : ℕ) : ℝ) + 2)).toContinuousLinearEquiv.toContinuousLinearMap
  let K : TensorHs (I := I) (M := M) q 0 0 ((0 : ℕ) : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) q 0 0 0 :=
    (TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((0 : ℕ) : ℝ) = 0)).toContinuousLinearEquiv.toContinuousLinearMap
  let L := K.comp ((lapDiffHs (I := I) (M := M) q h 0).comp J)
  let R := lapDiffA20 (I := I) (M := M) g_fam T s
  change L u = R u
  have hdense : DenseRange
      (ScalarH2Core (I := I) (M := M) q).subtype :=
    (tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := q) (r := 0) (s := 0) (σ := 2)).denseRange_val
  have heq :
      L ∘ (ScalarH2Core (I := I) (M := M) q).subtype =
        R ∘ (ScalarH2Core (I := I) (M := M) q).subtype := by
    funext v
    let U : SmoothCcTensor q 0 0 :=
      tensorHsSmoothRepr (I := I) (M := M) v.1 v.2
    have hrepr :
        ccTensorToHs (I := I) (M := M) q 0 2 U = v.1 := by
      simpa only [U, ccToHsLin_apply] using
        (ccToHsLin_repr (I := I) (M := M) q 0
          (show (0 : ℝ) ≤ 2 by norm_num) v.1 v.2)
    change L v.1 = R v.1
    rw [← hrepr]
    have hJ :
        J (ccTensorToHs (I := I) (M := M) q 0 2 U) =
          ccTensorToHs (I := I) (M := M) q 0 (((0 : ℕ) : ℝ) + 2) U := by
      apply TensorHs.ext
      funext i
      rfl
    rw [show L (ccTensorToHs (I := I) (M := M) q 0 2 U) =
        ccTensorToHs (I := I) (M := M) q 0 0
          (scalarLapDiffCc (I := I) q h U) by
      change K (lapDiffHs (I := I) (M := M) q h 0
          (J (ccTensorToHs (I := I) (M := M) q 0 2 U))) = _
      rw [hJ, lapDiffHs_apply_ccTensorToHs (I := I) (M := M)]
      apply TensorHs.ext
      funext i
      rfl]
    apply TensorHs.ext
    funext i
    rw [ccTensorToHs_coeff]
    have hc := congrArg
      (fun Z : TensorL2 0 0 q =>
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) q 0 0) Z i)
      (hcore s hs v)
    simp only [tensorHsZeroEquivL2_tensorL2Coeff] at hc
    rw [lapDiffCore_eq_cc (I := I) (M := M)] at hc
    simpa only [R, q, h, U, hrepr] using hc.symm
  have hfun := hdense.equalizer L.continuous R.continuous heq
  exact congr_fun hfun u

theorem lapHs_dyn_on
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) {tau : ℝ}
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular)
    (m k : ℕ)
    (U : ℝ → TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0
      ((m : ℝ) + 2))
    (hU : ContDiffOn ℝ k U (Set.Ioo (0 : ℝ) tau)) :
    ContDiffOn ℝ k
      (fun s => lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
        (g_fam ((T : ℝ) - s)) m (U s))
      (Set.Ioo (0 : ℝ) tau) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : (m : ℝ) + ((1 : ℕ) : ℝ) ≤ (m : ℝ) + 2)
  let D₂ := iterCovGradHs (I := I) (M := M) q 0 2 m
  let D₁ := (iterCovGradHs (I := I) (M := M) q 0 1 m).comp J
  let V₂ : ℝ → TensorHs (I := I) (M := M) q 0 (0 + 2) (m : ℝ) :=
    fun s => D₂ (U s)
  let V₁ : ℝ → TensorHs (I := I) (M := M) q 0 (0 + 1) (m : ℝ) :=
    fun s => D₁ (U s)
  have hV₂ : ContDiffOn ℝ k V₂ (Set.Ioo (0 : ℝ) tau) := by
    have hc := D₂.contDiff.comp_contDiffOn hU
    have hfun : D₂ ∘ U = V₂ := by
      funext s
      rfl
    rw [hfun] at hc
    exact hc
  have hV₁ : ContDiffOn ℝ k V₁ (Set.Ioo (0 : ℝ) tau) := by
    have hc := D₁.contDiff.comp_contDiffOn hU
    have hfun : D₁ ∘ U = V₁ := by
      funext s
      rfl
    rw [hfun] at hc
    exact hc
  have hback : Set.Ioo (0 : ℝ) tau ⊆
      {s : ℝ | (T : ℝ) - s ∈ D.regular} := by
    intro s hs
    exact hreg s ⟨hs.1.le, hs.2.le⟩
  have h₂ := appHs_dyn_fin (I := I) (M := M) q 2 0 m k
    (fun s => scalarTraceCoeff (I := I) q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (scalarTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback) V₂ hV₂
  have h₁ := appHs_dyn_fin (I := I) (M := M) q 1 0 m k
    (fun s => connTraceCoeff (I := I) q (g_fam ((T : ℝ) - s)))
    isOpen_Ioo
    (connTrace_rev_on (I := I) (M := M) g_fam hG q (T : ℝ) hback) V₁ hV₁
  refine (h₂.sub h₁).congr ?_
  intro s _hs
  rw [lapHs_eq (I := I) (M := M)]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/ExactFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/TimeDependence.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

theorem scalarPot_dyn_fin
    (q : SmoothRiemannianMetric I M)
    (zeta : Real → C^∞⟮I, M; Real⟯) {S : Set Real} (hS : IsOpen S)
    (hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ S))
    (m k : ℕ)
    (U : Real → TensorHs (I := I) (M := M) q 0 0 (m : Real))
    (hU : ContDiffOn Real k U S) :
    ContDiffOn Real k
      (fun t => scalarPotHs (I := I) (M := M) q (zeta t) m (U t)) S := by
  have hcoeff := scalarCc_joint (I := I) (M := M) q zeta hzeta
  have happ := appHs_dyn_fin (I := I) (M := M) q 0 0 m k
    (fun t => scalarCc (I := I) (M := M) q (zeta t)) hS hcoeff U hU
  refine happ.congr ?_
  intro t ht
  exact scalarPotHs_app (I := I) (M := M) q (zeta t) m (U t)

theorem scalarPot_dyn_cd
    (q : SmoothRiemannianMetric I M)
    (zeta : Real → C^∞⟮I, M; Real⟯) {S : Set Real} (hS : IsOpen S)
    (hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ S))
    (m : ℕ)
    (U : Real → TensorHs (I := I) (M := M) q 0 0 (m : Real))
    (hU : ContDiffOn Real ∞ U S) :
    ContDiffOn Real ∞
      (fun t => scalarPotHs (I := I) (M := M) q (zeta t) m (U t)) S := by
  rw [contDiffOn_infty] at hU ⊢
  intro k
  exact scalarPot_dyn_fin (I := I) (M := M) q zeta hS hzeta m k U (hU k)

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Potential/TimeDependence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Subsequence.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

open Classical in
structure IsConjGalerkinSubseq
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : D.RegularTime) (tau : Real) (u0 : SmoothCcTensor
      (S.family.metric (T : Real)) 0 0)
    (V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real)
    (phi : Nat → Nat)
    (ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real) : Prop where
  cont : ∀ N i, i ∈ eigenFinset (I := I) (M := M)
    (S.family.metric (T : Real)) 0 0 N →
    ContinuousOn (fun t => V N t i) (Icc (0 : Real) tau)
  deriv : ∀ N t, t ∈ Ico (0 : Real) tau →
    ∀ i, i ∈ eigenFinset (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 N →
      HasDerivWithinAt (fun r => V N r i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
          (scalarGalerkinPert (I := I) (M := M) S T t
            (scalarGalerkinVec (I := I) (M := M)
              (S.family.metric (T : Real))
              (eigenFinset (I := I) (M := M)
                (S.family.metric (T : Real)) 0 0 N) (V N t) 2)).coeff i)
        (Ici t) t
  initial : ∀ N i, i ∈ eigenFinset (I := I) (M := M)
    (S.family.metric (T : Real)) 0 0 N →
    V N 0 i = tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        (S.family.metric (T : Real)) 0 0) (SmoothCcTensor.toL2 u0) i
  support : ∀ N t i, i ∉ eigenFinset (I := I) (M := M)
    (S.family.metric (T : Real)) 0 0 N → V N t i = 0
  pert_cont : ContinuousOn
    (fun t => scalarGalerkinPert (I := I) (M := M) S T t)
    (Icc (0 : Real) tau)
  energy : ∀ k : Nat, ∃ Bound : Real, ∀ N t,
    t ∈ Icc (0 : Real) tau →
      galerkinEnergy (I := I) (M := M)
        (eigenFinset (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 N) (V N) (k : Real) t ≤ Bound
  mono : StrictMono phi
  lim_cont : ∀ i, Continuous (fun t => ulim t i)
  convergence : ∀ i, TendstoUniformlyOn (fun n t => V (phi n) t i)
    (fun t => ulim t i) atTop (Icc (0 : Real) tau)
  lim_initial : ∀ i, ulim 0 i = tensorL2Coeff (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) (SmoothCcTensor.toL2 u0) i
  lim_mass : ∀ k : Nat, ∃ Bound : Real, ∀ t ∈ Icc (0 : Real) tau,
    Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (k : Real) *
      (ulim t i) ^ 2) ∧
      ∑' i, tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2 ≤ Bound

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem galerkin_lim_mass
    (q : SmoothRiemannianMetric I M) {tau : Real}
    (Fs : Nat → Finset (TensorEigenIdx (I := I) (M := M) q 0 0))
    (phi : Nat → Nat)
    (V : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (ulim : Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real)
    (hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop)
    (hconv : ∀ i, TendstoUniformlyOn
      (fun n t => V (phi n) t i) (fun t => ulim t i)
      atTop (Icc (0 : Real) tau))
    (henergy : ∀ k : Nat, ∃ Bound : Real, ∀ N t,
      t ∈ Icc (0 : Real) tau →
        galerkinEnergy (I := I) (M := M) (Fs N) (V N) (k : Real) t ≤ Bound) :
    ∀ k : Nat, ∃ Bound : Real, ∀ t ∈ Icc (0 : Real) tau,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2) ∧
      ∑' i, tensorSobolevWeight (I := I) (M := M) i (k : Real) *
        (ulim t i) ^ 2 ≤ Bound := by
  intro k
  obtain ⟨Bound, hBound⟩ := henergy k
  refine ⟨Bound, ?_⟩
  intro t ht
  apply fatou_sq_mass (fun n => Fs (phi n)) hFs_phi
    (fun i => tensorSobolevWeight (I := I) (M := M) i (k : Real))
    (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i (k : Real))
    (fun n i => V (phi n) t i) (ulim t)
    (fun i => (hconv i).tendsto_at ht) Bound
  intro n
  simpa only [galerkinEnergy] using hBound (phi n) t ht

open Classical in
private theorem galerkin_lim_initial
    {Idx : Type*} {tau : Real}
    (Fs : Nat → Finset Idx) (phi : Nat → Nat)
    (V : Nat → Real → Idx → Real) (ulim : Real → Idx → Real)
    (a : Idx → Real) (htau0 : (0 : Real) ∈ Icc (0 : Real) tau)
    (hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop)
    (hconv : ∀ i, TendstoUniformlyOn
      (fun n t => V (phi n) t i) (fun t => ulim t i)
      atTop (Icc (0 : Real) tau))
    (hinit : ∀ N i, i ∈ Fs N → V N 0 i = a i) :
    ∀ i, ulim 0 i = a i := by
  intro i
  have hlim := (hconv i).tendsto_at htau0
  have hev : ∀ᶠ n in atTop, i ∈ Fs (phi n) := by
    have hsingle : ∀ᶠ n in atTop, ({i} : Finset Idx) ⊆ Fs (phi n) :=
      hFs_phi.eventually_ge_atTop {i}
    filter_upwards [hsingle] with n hn
    exact hn (Finset.mem_singleton_self i)
  have hinit_lim : Tendsto (fun n => V (phi n) 0 i) atTop (𝓝 (a i)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hev] with n hn
    exact hinit (phi n) i hn
  exact tendsto_nhds_unique hlim hinit_lim

open Classical in
private theorem support_right_lip
    {Idx : Type*} {tau : Real}
    (F : Nat → Finset Idx) (u du : Nat → Real → Idx → Real)
    (L : Idx → NNReal)
    (hcont : ∀ N i, i ∈ F N →
      ContinuousOn (fun t => u N t i) (Icc (0 : Real) tau))
    (hderiv : ∀ N t, t ∈ Ico (0 : Real) tau → ∀ i, i ∈ F N →
      HasDerivWithinAt (fun r => u N r i) (du N t i) (Ici t) t)
    (hsupp : ∀ N t i, i ∉ F N → u N t i = 0)
    (hdu : ∀ N t, t ∈ Ico (0 : Real) tau → ∀ i, i ∈ F N →
      ‖du N t i‖ ≤ (L i : Real)) :
    ∀ N i, LipschitzOnWith (L i) (fun t => u N t i)
      (Icc (0 : Real) tau) := by
  intro N i
  have hc : ContinuousOn (fun t => u N t i) (Icc (0 : Real) tau) := by
    by_cases hi : i ∈ F N
    · exact hcont N i hi
    · have hz : (fun t : Real => u N t i) = fun _ => 0 := by
        funext t
        exact hsupp N t i hi
      rw [hz]
      exact continuousOn_const
  let f' : Real → Real := fun t => if i ∈ F N then du N t i else 0
  apply right_lipschitz (f' := f') hc
  · intro t ht
    by_cases hi : i ∈ F N
    · simpa only [f', ite_eq_left hi] using hderiv N t ht i hi
    · have hz : (fun r : Real => u N r i) = fun _ => 0 := by
        funext r
        exact hsupp N r i hi
      rw [hz]
      simpa only [f', ite_eq_right hi] using
        (hasDerivWithinAt_const t (Ici t) (0 : Real))
  · intro t ht
    by_cases hi : i ∈ F N
    · simpa only [f', ite_eq_left hi] using hdu N t ht i hi
    · simp only [f', ite_eq_right hi, norm_zero]
      positivity

private lemma real_abs_neg_mul_add_le {lam v c A K : ℝ} (hlam : 0 ≤ lam)
    (hv : |v| ≤ A) (hc : |c| ≤ K) : |-lam * v + c| ≤ lam * A + K := by
  calc |-lam * v + c| ≤ |-lam * v| + |c| := abs_add_le _ _
    _ = lam * |v| + |c| := by rw [abs_mul, abs_neg, abs_of_nonneg hlam]
    _ ≤ lam * A + K := add_le_add (mul_le_mul_of_nonneg_left hv hlam) hc

private lemma scalarGalerkinPert_continuousOn_of_parts
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : D.RegularTime) {tau : Real}
    (h2 : ContinuousOn (fun t => lapDiffA20 (I := I) (M := M) S.family.metric T t)
      (Icc (0 : Real) tau))
    (h1 : ContinuousOn (fun t => conjA1 (I := I) (M := M) S T t)
      (Icc (0 : Real) tau)) :
    ContinuousOn (fun t => scalarGalerkinPert (I := I) (M := M) S T t)
      (Icc (0 : Real) tau) := by
  let Inc : TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 2 →L[Real]
      TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 :=
    tensorHsInclusion (I := I) (M := M)
      (g := S.family.metric (T : Real)) (r := 0) (s := 0)
      (show (1 : Real) ≤ 2 by norm_num)
  have hPot := h1.clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Icc (0 : Real) tau))
  have hsum := h2.add hPot
  exact hsum

theorem galerkin_subseq_on
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : D.RegularTime) {tau : Real} (htau : 0 < tau)
    (hsolve :
      let q := S.family.metric (T : Real)
      ∀ (u0 : SmoothCcTensor q 0 0)
        (Fs : Nat → Finset (TensorEigenIdx (I := I) (M := M) q 0 0)),
        ∃ V : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          (∀ N i, i ∈ Fs N →
            ContinuousOn (fun t => V N t i) (Set.Icc (0 : Real) tau)) ∧
          (∀ N t, t ∈ Set.Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
            HasDerivWithinAt (fun r => V N r i)
              (-(TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
                (scalarGalerkinPert (I := I) (M := M) S T t
                  (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
              (Set.Ici t) t) ∧
          (∀ N i, i ∈ Fs N →
            V N 0 i =
              tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator
                  (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2 u0) i) ∧
          (∀ N t i, i ∉ Fs N → V N t i = 0) ∧
          ∀ k : Nat, ∃ Bound : Real, ∀ N t,
            t ∈ Set.Icc (0 : Real) tau →
              galerkinEnergy (I := I) (M := M) (Fs N) (V N)
                (k : Real) t ≤ Bound)
    (hpert_cont : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Set.Icc (0 : Real) tau)) :
    let q := S.family.metric (T : Real)
    ∀ u0 : SmoothCcTensor q 0 0,
        ∃ V : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        ∃ phi : Nat → Nat,
        ∃ ulim : Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          IsConjGalerkinSubseq (I := I) (M := M) S T tau u0 V phi ulim := by
  classical
  dsimp only at hsolve ⊢
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  intro u0
  let Fs : Nat → Finset (TensorEigenIdx (I := I) (M := M) q 0 0) :=
    eigenFinset (I := I) (M := M) q 0 0
  obtain ⟨V, hcontE, hderivE, hinit, hsupp, henergyE⟩ := hsolve u0 Fs
  have hcont : ∀ N i, i ∈ Fs N →
      ContinuousOn (fun t => V N t i) (Icc (0 : Real) tau) := by
    intro N i hi
    exact hcontE N i hi
  have hderiv : ∀ N t, t ∈ Ico (0 : Real) tau → ∀ i, i ∈ Fs N →
      HasDerivWithinAt (fun r => V N r i)
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
          (scalarGalerkinPert (I := I) (M := M) S T t
            (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i)
        (Ici t) t := by
    intro N t ht i hi
    exact hderivE N t ht i hi
  have henergy : ∀ k : Nat, ∃ Bound : Real, ∀ N t,
      t ∈ Icc (0 : Real) tau →
        galerkinEnergy (I := I) (M := M) (Fs N) (V N) (k : Real) t ≤ Bound := by
    intro k
    obtain ⟨Bound, hBound⟩ := henergyE k
    exact ⟨Bound, hBound⟩
  obtain ⟨B0, hB0⟩ := henergy 0
  obtain ⟨B2, hB2⟩ := henergy 2
  have htau0 : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, htau.le⟩
  have hB0_nonneg : 0 ≤ B0 :=
    (galerkinEnergy_nonneg (I := I) (M := M) (Fs 0) (V 0) 0 0).trans
      (by simpa only [Nat.cast_zero] using hB0 0 0 htau0)
  have hcoord_sq (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      (V N t i) ^ 2 ≤ B0 := by
    by_cases hi : i ∈ Fs N
    · have hterm :
          tensorSobolevWeight (I := I) (M := M) i 0 * (V N t i) ^ 2 ≤
            galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 t := by
        rw [galerkinEnergy]
        exact Finset.single_le_sum (fun j _ =>
          mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) j 0)
            (sq_nonneg _)) hi
      calc
        (V N t i) ^ 2 =
            tensorSobolevWeight (I := I) (M := M) i 0 * (V N t i) ^ 2 := by
              rw [tensorSobolevWeight_zero, one_mul]
        _ ≤ galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 t := hterm
        _ ≤ B0 := by simpa only [Nat.cast_zero] using hB0 N t ht
    · rw [hsupp N t i hi]
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hB0_nonneg
  have hcoord (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      |V N t i| ≤ Real.sqrt B0 := by
    calc
      |V N t i| = Real.sqrt ((V N t i) ^ 2) :=
        (Real.sqrt_sq_eq_abs (V N t i)).symm
      _ ≤ Real.sqrt B0 := Real.sqrt_le_sqrt (hcoord_sq N t ht i)
  obtain ⟨Cp, hCp⟩ :=
    scalar_galerkin_perturbation_uniform_bound_on (I := I) (M := M) S T hpert_cont
  let Kpert : Real := Cp
  have hKpert : 0 ≤ Kpert := by
    dsimp only [Kpert]
    exact Cp.property
  have hvec_norm (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      ‖scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2‖ ≤
        Real.sqrt B2 := by
    have hsq :
        ‖scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2‖ ^ 2 ≤ B2 := by
      rw [galerkinVec_norm_sq (I := I) (M := M)]
      convert hB2 N t ht using 1
      norm_num [galerkinEnergy]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hpert_apply (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (v : TensorHs (I := I) (M := M) q 0 0 2) :
      ‖scalarGalerkinPert (I := I) (M := M) S T t v‖ ≤ Kpert * ‖v‖ := by
    exact ((scalarGalerkinPert (I := I) (M := M) S T t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by
        simpa only [Kpert] using hCp t ht) (norm_nonneg v))
  have hforce (N : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau)
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      |(scalarGalerkinPert (I := I) (M := M) S T t
        (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i| ≤
          Kpert * Real.sqrt B2 := by
    let v := scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2
    have hcoeff := abs_coeff_le_norm (I := I) (M := M) i
      (scalarGalerkinPert (I := I) (M := M) S T t v)
    have hcoeff' :
        |(scalarGalerkinPert (I := I) (M := M) S T t v).coeff i| ≤
          ‖scalarGalerkinPert (I := I) (M := M) S T t v‖ := by
      simpa only [tensorSobolevWeight_zero, Real.sqrt_one, inv_one, one_mul]
        using hcoeff
    exact hcoeff'.trans ((hpert_apply t ht v).trans
      (mul_le_mul_of_nonneg_left (hvec_norm N t ht) hKpert))
  let rhs : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    fun N t i =>
      -(TensorEigenIdx.lambda (I := I) (M := M) i) * V N t i +
        (scalarGalerkinPert (I := I) (M := M) S T t
          (scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N t) 2)).coeff i
  let L : TensorEigenIdx (I := I) (M := M) q 0 0 → NNReal := fun i =>
    ⟨TensorEigenIdx.lambda (I := I) (M := M) i * Real.sqrt B0 +
      Kpert * Real.sqrt B2, by
        exact add_nonneg
          (mul_nonneg (tensor_lambda_nonneg (I := I) (M := M) i)
            (Real.sqrt_nonneg B0))
          (mul_nonneg hKpert (Real.sqrt_nonneg B2))⟩
  have hrhs_bound (N : Nat) (t : Real) (ht : t ∈ Ico (0 : Real) tau)
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) (hi : i ∈ Fs N) :
      ‖rhs N t i‖ ≤ (L i : Real) := by
    have ht' : t ∈ Icc (0 : Real) tau := Set.Ico_subset_Icc_self ht
    have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have h := real_abs_neg_mul_add_le hlam (hcoord N t ht' i) (hforce N t ht' i)
    have hL : (L i : Real) =
        TensorEigenIdx.lambda (I := I) (M := M) i * Real.sqrt B0 +
          Kpert * Real.sqrt B2 := by
      rfl
    rw [hL]
    simpa only [Real.norm_eq_abs, rhs] using h
  have hlip := support_right_lip (tau := tau) Fs V rhs L hcont
    (by
      intro N t ht i hi
      simpa only [rhs] using hderiv N t ht i hi)
    hsupp hrhs_bound
  have hC : ∀ _ : TensorEigenIdx (I := I) (M := M) q 0 0,
      0 ≤ Real.sqrt B0 := fun _ => Real.sqrt_nonneg B0
  let Kq := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  let : Countable (TensorEigenIdx (I := I) (M := M) q 0 0) :=
    DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.countable_tensorEigenIdx
      (I := I) (M := M) (g := q) (r := 0) (s := 0) Kq
  obtain ⟨phi, hphi, ulim, hulim_cont, hconv⟩ :=
    galerkin_subseq (hτ := htau.le) V (fun _ => Real.sqrt B0) hC L
      (fun N t ht i => hcoord N t ht i) hlip
  have hFs : Tendsto Fs atTop atTop := by
    simpa only [Fs] using eigenFinset_tendsto (I := I) (M := M) q 0 0
  have hFs_phi : Tendsto (fun n => Fs (phi n)) atTop atTop :=
    hFs.comp hphi.tendsto_atTop
  have hlim_initial := galerkin_lim_initial (tau := tau) Fs phi V ulim
    (fun i => tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
      (SmoothCcTensor.toL2 u0) i)
    htau0 hFs_phi hconv hinit
  have hlim_mass := galerkin_lim_mass (I := I) (M := M) (tau := tau)
    q Fs phi V ulim hFs_phi hconv henergy
  refine ⟨V, phi, ulim, {
    cont := by simpa only [Fs] using hcont
    deriv := by simpa only [Fs, q] using hderiv
    initial := by simpa only [Fs, q] using hinit
    support := by simpa only [Fs, q] using hsupp
    pert_cont := hpert_cont
    energy := by simpa only [Fs, q] using henergy
    mono := hphi
    lim_cont := hulim_cont
    convergence := hconv
    lim_initial := by simpa only [q] using hlim_initial
    lim_mass := by simpa only [q] using hlim_mass
  }⟩

theorem scalar_galerkin_subseq
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) :
    let q := S.family.metric (T : Real)
    ∃ tau : Real, 0 < tau ∧ tau ≤ 1 ∧
      ∀ u0 : SmoothCcTensor q 0 0,
        ∃ V : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        ∃ phi : Nat → Nat,
        ∃ ulim : Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
          IsConjGalerkinSubseq (I := I) (M := M) S T tau u0 V phi ulim := by
  classical
  dsimp only
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have hgal := scalar_galerkin_bound (I := I) (M := M) S hS T
  dsimp at hgal
  obtain ⟨tauE, htauE, htauE_one, hsolve⟩ := hgal
  obtain ⟨tau2, htau2, _htau2_one, hcont2, _hmeas2, _hbound2,
      _hboundAE2⟩ :=
    lapDiffA20_short (I := I) (M := M) S.family.metric hS.smoothMetric T
      (epsilon := (1 : Real)) zero_lt_one
  obtain ⟨tau1, htau1, _htau1_one, _C1, hcont1, _hmeas1, _hbound1,
      _hboundAE1⟩ := conjA1_short (I := I) (M := M) S hS T
  let tau : Real := min tauE (min tau2 tau1)
  have htau : 0 < tau := by
    dsimp only [tau]
    exact lt_min htauE (lt_min htau2 htau1)
  have htauE' : tau ≤ tauE := min_le_left _ _
  have htau2' : tau ≤ tau2 :=
    (min_le_right tauE (min tau2 tau1)).trans (min_le_left tau2 tau1)
  have htau1' : tau ≤ tau1 :=
    (min_le_right tauE (min tau2 tau1)).trans (min_le_right tau2 tau1)
  have htau_one : tau ≤ 1 := htauE'.trans htauE_one
  have hIccE : Icc (0 : Real) tau ⊆ Icc (0 : Real) tauE :=
    fun _ ht => ⟨ht.1, ht.2.trans htauE'⟩
  have hIcoE : Ico (0 : Real) tau ⊆ Ico (0 : Real) tauE :=
    fun _ ht => ⟨ht.1, ht.2.trans_le htauE'⟩
  have hIcc2 : Icc (0 : Real) tau ⊆ Icc (0 : Real) tau2 :=
    fun _ ht => ⟨ht.1, ht.2.trans htau2'⟩
  have hIcc1 : Icc (0 : Real) tau ⊆ Icc (0 : Real) tau1 :=
    fun _ ht => ⟨ht.1, ht.2.trans htau1'⟩
  let Inc : TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
      TensorHs (I := I) (M := M) q 0 0 1 :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (show (1 : Real) ≤ 2 by norm_num)
  have hPot := (hcont1.mono hIcc1).clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Icc 0 tau))
  have hpert : ContinuousOn
      (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t)
      (Icc (0 : Real) tau) := by
    have hfun :
        (fun t : Real ↦ scalarGalerkinPert (I := I) (M := M) S T t) =
          ((fun t : Real ↦ lapDiffA20 (I := I) (M := M) S.family.metric T t) +
            fun t : Real ↦ (conjA1 (I := I) (M := M) S T t).comp Inc) := by
      funext t
      with_unfolding_all
        rfl
    rw [hfun]
    exact (hcont2.mono hIcc2).add hPot
  refine ⟨tau, htau, htau_one, ?_⟩
  apply galerkin_subseq_on (I := I) (M := M) S T htau
  · dsimp
    intro u0 Fs
    obtain ⟨V, hcont, hderiv, hinit, hsupp, henergy⟩ := hsolve u0 Fs
    refine ⟨V, ?_, ?_, hinit, hsupp, ?_⟩
    · intro N i hi
      exact (hcont N i hi).mono hIccE
    · intro N t ht i hi
      exact hderiv N t (hIcoE ht) i hi
    · intro k
      obtain ⟨Bound, hBound⟩ := henergy k
      exact ⟨Bound, fun N t ht => hBound N t (hIccE ht)⟩
  · exact hpert

noncomputable def galerkinLimHs
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
    TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) where
  coeff := ulim t
  weighted_summable := ((hlim.lim_mass m).choose_spec t ht).1

noncomputable def galerkinLimPath
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Icc (0 : Real) tau → TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
  fun t => galerkinLimHs hlim m t t.2

theorem galerkinLimPath_cont
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Continuous (galerkinLimPath hlim m) := by
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  let W : Icc (0 : Real) tau →
      TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
    galerkinLimPath hlim (m + 1)
  obtain ⟨B, hB⟩ := hlim.lim_mass (m + 1)
  have hW_bound (t : Icc (0 : Real) tau) : ‖W t‖ ≤ Real.sqrt B := by
    have hsq : ‖W t‖ ^ 2 ≤ B := by
      rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
      simpa only [W, galerkinLimPath, galerkinLimHs, q] using (hB t t.2).2
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcoeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t => (W t).coeff i) := by
    have hfun : (fun t => (W t).coeff i) =
        (fun t : Real => ulim t i) ∘ Subtype.val := by
      funext t
      with_unfolding_all
        rfl
    rw [hfun]
    exact (hlim.lim_cont i).comp continuous_subtype_val
  have hcont := cont_of_coeff (I := I) (M := M) hm W
    (Real.sqrt_nonneg B) hW_bound hcoeff
  have heq : (fun t =>
      tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
        hm.le (W t)) = galerkinLimPath hlim m := by
    funext t
    apply TensorHs.ext
    funext i
    simp only [W, galerkinLimPath, galerkinLimHs, q, tensorHsInclusion_coeff_apply]
  rw [heq] at hcont
  exact hcont

theorem galerkinLim_tendsto
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
    Tendsto
      (fun n =>
        scalarGalerkinVec (I := I) (M := M)
          (S.family.metric (T : Real))
          (eigenFinset (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0 (phi n))
          (V (phi n) t) (m : Real))
      atTop (𝓝 (galerkinLimHs hlim m t ht)) := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  set u : Nat → TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := fun n =>
    scalarGalerkinVec (I := I) (M := M) q
      (eigenFinset (I := I) (M := M) q 0 0 (phi n))
      (V (phi n) t) ((m + 1 : Nat) : Real) with hu_def
  set W : TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := galerkinLimHs hlim (m + 1) t ht with hW_def
  set d : Nat → TensorHs (I := I) (M := M) q 0 0
      ((m + 1 : Nat) : Real) := fun n => u n - W with hd_def
  have hW_coeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      W.coeff i = ulim t i := by
    rw [hW_def]
    rfl
  obtain ⟨Bu, hBu⟩ := hlim.energy (m + 1)
  obtain ⟨BW, hBW⟩ := hlim.lim_mass (m + 1)
  have hu_sq (n : Nat) : ‖u n‖ ^ 2 ≤ Bu := by
    rw [hu_def, galerkinVec_norm_sq (I := I) (M := M)]
    simpa only [q, galerkinEnergy] using hBu (phi n) t ht
  have hW_sq : ‖W‖ ^ 2 ≤ BW := by
    rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
    simpa only [hW_coeff] using (hBW t ht).2
  have hu_norm (n : Nat) : ‖u n‖ ≤ Real.sqrt Bu := by
    calc
      ‖u n‖ = Real.sqrt (‖u n‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt Bu := Real.sqrt_le_sqrt (hu_sq n)
  have hW_norm : ‖W‖ ≤ Real.sqrt BW := by
    calc
      ‖W‖ = Real.sqrt (‖W‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt BW := Real.sqrt_le_sqrt hW_sq
  have hF : Tendsto
      (fun n => eigenFinset (I := I) (M := M) q 0 0 (phi n))
      atTop atTop :=
    (eigenFinset_tendsto (I := I) (M := M) q 0 0).comp
      hlim.mono.tendsto_atTop
  have hmem (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ∀ᶠ n in atTop,
        i ∈ eigenFinset (I := I) (M := M) q 0 0 (phi n) := by
    have hs : ∀ᶠ n in atTop,
        ({i} : Finset (TensorEigenIdx (I := I) (M := M) q 0 0)) ⊆
          eigenFinset (I := I) (M := M) q 0 0 (phi n) :=
      hF.eventually_ge_atTop {i}
    filter_upwards [hs] with n hn
    exact hn (Finset.mem_singleton_self i)
  have hu_coeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Tendsto (fun n => (u n).coeff i) atTop (𝓝 (ulim t i)) := by
    refine ((hlim.convergence i).tendsto_at ht).congr' ?_
    filter_upwards [hmem i] with n hn
    rw [hu_def, scalarGalerkinVec_coeff, ite_eq_left hn]
  have hsub_coeff
      (a b : TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real))
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      (a - b).coeff i = a.coeff i - b.coeff i := by
    simp only [sub_eq_add_neg, TensorHs.add_coeff, TensorHs.neg_coeff]
  have hd_coeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Tendsto (fun n => (d n).coeff i) atTop (𝓝 0) := by
    have hc := (hu_coeff i).sub_const (W.coeff i)
    rw [hW_coeff i, sub_self] at hc
    refine hc.congr (fun n => ?_)
    rw [hd_def, hsub_coeff (u n) W i, hW_coeff i]
  let C : Real := Real.sqrt Bu + Real.sqrt BW
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hd_bound (n : Nat) : ‖d n‖ ≤ C := by
    calc
      ‖d n‖ = ‖u n - W‖ := by rw [hd_def]
      _ ≤ ‖u n‖ + ‖W‖ := norm_sub_le _ _
      _ ≤ Real.sqrt Bu + Real.sqrt BW := add_le_add (hu_norm n) hW_norm
      _ = C := rfl
  have hdown := tendsto_of_coeff
    (I := I) (M := M) (g := q) (r := 0) (s := 0)
    (σ' := (m : Real)) (σ'' := ((m + 1 : Nat) : Real))
    hm d hC hd_bound hd_coeff
  have hinc_u (n : Nat) :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le (u n) =
        scalarGalerkinVec (I := I) (M := M) q
          (eigenFinset (I := I) (M := M) q 0 0 (phi n))
          (V (phi n) t) (m : Real) := by
    simpa only [hu_def] using
      scalarGalerkinVec_inc (I := I) (M := M) q
        (eigenFinset (I := I) (M := M) q 0 0 (phi n))
        (V (phi n) t) hm.le
  have hinc_W :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le W =
        galerkinLimHs hlim m t ht := by
    apply TensorHs.ext
    funext i
    rw [tensorHsInclusion_coeff_apply, hW_coeff i]
    rfl
  have hinc_d (n : Nat) :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hm.le (d n) =
        scalarGalerkinVec (I := I) (M := M) q
            (eigenFinset (I := I) (M := M) q 0 0 (phi n))
            (V (phi n) t) (m : Real) -
          galerkinLimHs hlim m t ht := by
    rw [hd_def, map_sub, hinc_u n, hinc_W]
  have hnorm : Tendsto
      (fun n =>
        ‖scalarGalerkinVec (I := I) (M := M) q
            (eigenFinset (I := I) (M := M) q 0 0 (phi n))
            (V (phi n) t) (m : Real) - galerkinLimHs hlim m t ht‖)
      atTop (𝓝 0) := by
    refine hdown.congr (fun n => ?_)
    rw [hinc_d n]
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  exact tendsto_sub_nhds_zero_iff.mp hsub

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Subsequence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Strong.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators Interval

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ODE

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

noncomputable def galerkinLimExt
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Real → TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
  Set.IccExtend hτ (galerkinLimPath hlim m)

@[simp] theorem galerkinLimExt_mem
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat)
    {t : Real} (ht : t ∈ Icc (0 : Real) tau) :
    galerkinLimExt hτ hlim m t = galerkinLimHs hlim m t ht := by
  rw [galerkinLimExt, Set.IccExtend_of_mem hτ _ ht]
  rfl

theorem galerkinLimExt_inc
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    {n m : Nat} (hnm : n ≤ m) {t : Real}
    (ht : t ∈ Icc (0 : Real) tau) :
    tensorHsInclusion (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0)
        (by exact_mod_cast hnm : (n : Real) ≤ (m : Real))
        (galerkinLimExt hτ hlim m t) =
      galerkinLimExt hτ hlim n t := by
  rw [galerkinLimExt_mem hτ hlim m ht, galerkinLimExt_mem hτ hlim n ht]
  apply TensorHs.ext
  funext i
  simp only [tensorHsInclusion_coeff_apply, galerkinLimHs]

theorem galerkinLimExt_cont
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) :
    Continuous (galerkinLimExt hτ hlim m) := by
  exact Continuous.Icc_extend' (galerkinLimPath_cont hlim m)

noncomputable def galerkinLimVelocity
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (t : Real) :
    TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 0 :=
  scalarScaleLap (I := I) (M := M) (S.family.metric (T : Real))
      (galerkinLimExt hτ hlim 2 t) +
    scalarGalerkinPert (I := I) (M := M) S T t (galerkinLimExt hτ hlim 2 t)

noncomputable def galerkinLimVelocityHs
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) (t : Real) :
    TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let U : TensorHs (I := I) (M := M) q 0 0 ((m : Real) + 2) :=
    TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((m + 2 : Nat) : Real) = (m : Real) + 2)
      (galerkinLimExt hτ hlim (m + 2) t)
  let Um : TensorHs (I := I) (M := M) q 0 0 (m : Real) :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (by norm_num) U
  tensorScaleLaplacian (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (m : Real) U +
    lapDiffHs (I := I) (M := M) q
      (S.family.metric ((T : Real) - t)) m U +
    scalarPotHs (I := I) (M := M) q
      (conjCoeff (I := I) (M := M) S ((T : Real) - t)) m Um

noncomputable def galerkinLimVelocityCan
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (m : Nat) (t : Real) :
    TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
  tensorHsInclusion (I := I) (M := M)
    (g := S.family.metric (T : Real)) (r := 0) (s := 0)
    (by exact_mod_cast Nat.le_succ m :
      (m : Real) ≤ ((m + 1 : Nat) : Real))
    (galerkinLimVelocityHs hτ hlim (m + 1) t)

theorem galerkinLimVelocity_cont
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ContinuousOn (galerkinLimVelocity hτ hlim) (Icc (0 : Real) tau) := by
  have hU : ContinuousOn (galerkinLimExt hτ hlim 2) (Icc (0 : Real) tau) :=
    (galerkinLimExt_cont hτ hlim 2).continuousOn
  exact
    ((scalarScaleLap (I := I) (M := M)
        (S.family.metric (T : Real))).continuous.comp_continuousOn hU).add
      (hlim.pert_cont.clm_apply hU)

theorem galerkinLimVelocity_lift
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ m : Nat, ∃ w : Icc (0 : Real) tau' →
          TensorHs (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0 (m : Real),
        Continuous w ∧
          (∀ t, tensorHsInclusion (I := I) (M := M)
              (g := S.family.metric (T : Real)) (r := 0) (s := 0)
              (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
            galerkinLimVelocity hτ.le hlim (t : Real)) ∧
          ∀ t, w t = galerkinLimVelocityCan hτ.le hlim m (t : Real) := by
  classical
  obtain ⟨tauN, htauN, _, hregN, hnorm⟩ :=
    lapDiffHs_norm (I := I) (M := M) S.family.metric hS.smoothMetric T
  obtain ⟨tauI, htauI, _, _, hinc⟩ :=
    lapDiffHs_inc (I := I) (M := M) S.family.metric hS.smoothMetric T
  obtain ⟨tauE, htauE, hEq⟩ :=
    mem_nhdsGE_iff_exists_Icc_subset.mp
      (lapDiffHs_eq_A20 (I := I) (M := M)
        S.family.metric hS.smoothMetric T)
  let tau' : Real := min tau (min tauN (min tauI tauE))
  have htau' : 0 < tau' := by
    dsimp only [tau']
    exact lt_min hτ (lt_min htauN (lt_min htauI htauE))
  have htau'_tau : tau' ≤ tau := by
    dsimp only [tau']
    exact min_le_left _ _
  have htau'_N : tau' ≤ tauN := by
    dsimp only [tau']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htau'_I : tau' ≤ tauI := by
    dsimp only [tau']
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have htau'_E : tau' ≤ tauE := by
    dsimp only [tau']
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hsubTau : Icc (0 : Real) tau' ⊆ Icc (0 : Real) tau :=
    Icc_subset_Icc le_rfl htau'_tau
  have hsubN : Icc (0 : Real) tau' ⊆ Icc (0 : Real) tauN :=
    Icc_subset_Icc le_rfl htau'_N
  have hsubI : Icc (0 : Real) tau' ⊆ Icc (0 : Real) tauI :=
    Icc_subset_Icc le_rfl htau'_I
  have hsubE : Icc (0 : Real) tau' ⊆ Icc (0 : Real) tauE :=
    Icc_subset_Icc le_rfl htau'_E
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let K : Set Real := Icc (0 : Real) tau'
  let R : Set Real := {s : Real | (T : Real) - s ∈ D.regular}
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s =>
    conjCoeff (I := I) (M := M) S ((T : Real) - s)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKR : K ⊆ R := by
    intro s hs
    change (T : Real) - s ∈ D.regular
    exact hregN s (hsubN hs)
  have hzeta : ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ R) := by
    with_unfolding_all
      change ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real Real) ∞
        (conjCoeffRev (I := I) (M := M) S (T : Real))
        ((Set.univ : Set M) ×ˢ
          {s : Real | (T : Real) - s ∈ D.regular})
    exact conjCoeff_rev (I := I) S hS T
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro m
  obtain ⟨B, hB⟩ := hlim.lim_mass (m + 1 + 2)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hnorm (m + 1)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    scalarPotHs_uniform (I := I) (M := M) q zeta
      (K := K) (S := R) hK hKR hzeta (m + 1)
  have hfac : 0 ≤ 1 + C₂ + C₁ := by positivity
  let C : Real := (1 + C₂ + C₁) * Real.sqrt B
  have hC_nn : 0 ≤ C := by
    exact mul_nonneg hfac (Real.sqrt_nonneg B)
  let W : Icc (0 : Real) tau' →
      TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
    fun t => galerkinLimVelocityHs hτ.le hlim (m + 1) t
  have hW_bound (t : Icc (0 : Real) tau') : ‖W t‖ ≤ C := by
    have htTau : (t : Real) ∈ Icc (0 : Real) tau := hsubTau t.2
    have htN : (t : Real) ∈ Icc (0 : Real) tauN := hsubN t.2
    let U : TensorHs (I := I) (M := M) q 0 0
        (((m + 1 : Nat) : Real) + 2) :=
      TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)
        (galerkinLimExt hτ.le hlim (m + 1 + 2) t)
    have hincU : ((m + 1 : Nat) : Real) ≤
        ((m + 1 : Nat) : Real) + 2 := by norm_num
    let Um : TensorHs (I := I) (M := M) q 0 0
        ((m + 1 : Nat) : Real) :=
      tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hincU U
    have hExtSq : ‖galerkinLimExt hτ.le hlim (m + 1 + 2) t‖ ^ 2 ≤ B := by
      rw [galerkinLimExt_mem hτ.le hlim (m + 1 + 2) htTau,
        TensorHs.norm_sq_eq_tsum]
      simpa only [galerkinLimHs] using (hB t htTau).2
    have hUnorm : ‖U‖ = ‖galerkinLimExt hτ.le hlim (m + 1 + 2) t‖ := by
      dsimp only [U]
      exact (TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)).norm_map _
    have hUSq : ‖U‖ ^ 2 ≤ B := by
      rw [hUnorm]
      exact hExtSq
    have hU : ‖U‖ ≤ Real.sqrt B := by
      have hsqrt := Real.sqrt_le_sqrt hUSq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hUm : ‖Um‖ ≤ ‖U‖ := by
      dsimp only [Um]
      exact tensorHsInclusion_norm_le (I := I) (M := M) hincU U
    have hLap :
        ‖tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U‖ ≤ ‖U‖ := by
      simpa only [tensorScaleLaplacian_apply] using
        norm_scaleLaplacianFun_le (I := I) (M := M) U
    have hDiff :
        ‖lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U‖ ≤ C₂ * ‖U‖ := by
      calc
        _ ≤ ‖lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1)‖ * ‖U‖ :=
          (lapDiffHs (I := I) (M := M) q
            (S.family.metric ((T : Real) - t)) (m + 1)).le_opNorm U
        _ ≤ C₂ * ‖U‖ :=
          mul_le_mul_of_nonneg_right (hC₂ t htN) (norm_nonneg U)
    have hPot :
        ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ ≤
          C₁ * ‖Um‖ := by
      calc
        _ ≤ ‖scalarPotHs (I := I) (M := M) q
              (zeta t) (m + 1)‖ * ‖Um‖ :=
          (scalarPotHs (I := I) (M := M) q
            (zeta t) (m + 1)).le_opNorm Um
        _ ≤ C₁ * ‖Um‖ :=
          mul_le_mul_of_nonneg_right
            (hC₁ t (by simpa only [K] using t.2)) (norm_nonneg Um)
    change ‖
      tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
        lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U +
        scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ ≤ C
    calc
      _ ≤ ‖tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
            lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U‖ +
          ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ :=
        norm_add_le _ _
      _ ≤ (‖tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U‖ +
            ‖lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U‖) +
          ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖U‖ + C₂ * ‖U‖) + C₁ * ‖Um‖ :=
        add_le_add (add_le_add hLap hDiff) hPot
      _ ≤ (‖U‖ + C₂ * ‖U‖) + C₁ * ‖U‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hUm hC₁_nn)
      _ = (1 + C₂ + C₁) * ‖U‖ := by ring
      _ ≤ (1 + C₂ + C₁) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left hU hfac
      _ = C := rfl
  have hW0 (t : Icc (0 : Real) tau') :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ ((m + 1 : Nat) : Real)) (W t) =
        galerkinLimVelocity hτ.le hlim (t : Real) := by
    have htTau : (t : Real) ∈ Icc (0 : Real) tau := hsubTau t.2
    have hk : (1 : Real) ≤ ((m + 1 : Nat) : Real) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have h0k : (0 : Real) ≤ ((m + 1 : Nat) : Real) :=
      zero_le_one.trans hk
    have hk2 : ((m + 1 : Nat) : Real) ≤
        ((m + 1 : Nat) : Real) + 2 := by norm_num
    have h2k2 : (2 : Real) ≤ ((m + 1 : Nat) : Real) + 2 := by
      linarith
    have h12 : (1 : Real) ≤ 2 := by norm_num
    have h02k : ((0 : Nat) : Real) + 2 ≤
        ((m + 1 : Nat) : Real) + 2 := by
      simpa only [Nat.cast_zero, zero_add] using h2k2
    have h20 : (2 : Real) = ((0 : Nat) : Real) + 2 := by norm_num
    have hzero : ((0 : Nat) : Real) = 0 := by norm_num
    let U₂ : TensorHs (I := I) (M := M) q 0 0 2 :=
      galerkinLimExt hτ.le hlim 2 t
    let U : TensorHs (I := I) (M := M) q 0 0
        (((m + 1 : Nat) : Real) + 2) :=
      TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)
        (galerkinLimExt hτ.le hlim (m + 1 + 2) t)
    let Um : TensorHs (I := I) (M := M) q 0 0
        ((m + 1 : Nat) : Real) :=
      tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hk2 U
    have hU2 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h2k2 U = U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i)
        (galerkinLimExt_inc hτ.le hlim
          (show 2 ≤ m + 1 + 2 by omega) htTau)
      simpa only [U, U₂, tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hUm1 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hk Um =
          tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h12 U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simpa only [Um, tensorHsInclusion_coeff_apply] using hi
    have hLap :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0)
              ((m + 1 : Nat) : Real) U) =
          scalarScaleLap (I := I) (M := M) q U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simp only [tensorHsInclusion_coeff_apply] at hi
      simp only [tensorHsInclusion_coeff_apply,
        tensorScaleLaplacian_coeff, scalarScaleLap_coeff]
      rw [hi]
    have hU0 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h02k U =
          TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h20 U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simpa only [tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hinc0 := hinc (n := 0) (m := m + 1) (Nat.zero_le _)
      (t : Real) (hsubI t.2)
    have happ := congrArg (fun L => L U) hinc0
    simp only [ContinuousLinearMap.comp_apply] at happ
    have hleft :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U) =
          TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (tensorHsInclusion (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h02k U)) := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0
          ((0 : Nat) : Real) => v.coeff i) happ
      simpa only [tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hDiff :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U) =
          lapDiffA20 (I := I) (M := M) S.family.metric T t U₂ := by
      calc
        _ = TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (tensorHsInclusion (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h02k U)) := hleft
        _ = TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (TensorHs.castEquiv (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h20 U₂)) := by rw [hU0]
        _ = lapDiffA20 (I := I) (M := M) S.family.metric T t U₂ :=
          hEq (hsubE t.2) U₂
    have hPot :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um) =
          scalarPotH0 (I := I) (M := M) q (zeta t)
            (tensorHsInclusion (I := I) (M := M)
              (g := q) (r := 0) (s := 0) h12 U₂) := by
      calc
        _ = scalarPotH0 (I := I) (M := M) q (zeta t)
            (tensorHsInclusion (I := I) (M := M)
              (g := q) (r := 0) (s := 0) hk Um) :=
          scalarPotHs_inc (I := I) (M := M) q (zeta t)
            (m + 1) hk Um
        _ = _ := by rw [hUm1]
    change tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) h0k
      (tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
        lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U +
        scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um) =
      galerkinLimVelocity hτ.le hlim t
    rw [map_add, map_add, hLap, hDiff, hPot]
    simp only [galerkinLimVelocity, scalarGalerkinPert, conjA1, zeta, q,
      add_apply, ContinuousLinearMap.comp_apply]
    rw [add_assoc]
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  have hvelCoeffOn
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContinuousOn
        (fun s : Real => (galerkinLimVelocity hτ.le hlim s).coeff i)
        (Icc (0 : Real) tau') := by
    exact (coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (σ := 0) i).continuous.comp_continuousOn
        ((galerkinLimVelocity_cont hτ.le hlim).mono hsubTau)
  have hvelCoeff
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau' =>
        (galerkinLimVelocity hτ.le hlim (t : Real)).coeff i) :=
    (hvelCoeffOn i).domRestrict
  have hcoeff
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau' => (W t).coeff i) := by
    refine (hvelCoeff i).congr ?_
    intro t
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i)
      (hW0 t)
    simpa only [tensorHsInclusion_coeff_apply] using hi.symm
  have hdown := cont_of_coeff (I := I) (M := M) hm W hC_nn hW_bound hcoeff
  let w : Icc (0 : Real) tau' →
      TensorHs (I := I) (M := M) q 0 0 (m : Real) := fun t =>
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) hm.le (W t)
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa only [w] using hdown
  · intro t
    apply TensorHs.ext
    funext i
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i)
      (hW0 t)
    simpa only [w, tensorHsInclusion_coeff_apply] using hi
  · intro t
    simp only [w, W, galerkinLimVelocityCan, q]

theorem galerkinLimVelocity_coeff
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (t : Real) (ht : t ∈ Icc (0 : Real) tau)
    (i : TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) :
    (galerkinLimVelocity hτ hlim t).coeff i =
      -TensorEigenIdx.lambda (I := I) (M := M) i * ulim t i +
        (scalarGalerkinPert (I := I) (M := M) S T t
          (galerkinLimHs hlim 2 t ht)).coeff i := by
  simp only [galerkinLimVelocity, TensorHs.add_coeff, scalarScaleLap_coeff,
    galerkinLimExt_mem hτ hlim 2 ht, galerkinLimHs]

private lemma conjGalerkinSubseq_mode_rhs_bounds
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M) S T tau u0 V phi ulim) :
    ∃ A K : Real, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ (N : Nat) (j : TensorEigenIdx (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0),
        ContinuousOn (fun r =>
          -TensorEigenIdx.lambda (I := I) (M := M) j * V N r j +
            (scalarGalerkinPert (I := I) (M := M) S T r
              (scalarGalerkinVec (I := I) (M := M) (S.family.metric (T : Real))
                (eigenFinset (I := I) (M := M)
                  (S.family.metric (T : Real)) 0 0 N) (V N r) 2)).coeff j)
          (Icc (0 : Real) tau)) ∧
      (∀ (N : Nat) (r : Real), r ∈ Icc (0 : Real) tau →
        ∀ j : TensorEigenIdx (I := I) (M := M) (S.family.metric (T : Real)) 0 0,
          ‖-TensorEigenIdx.lambda (I := I) (M := M) j * V N r j +
            (scalarGalerkinPert (I := I) (M := M) S T r
              (scalarGalerkinVec (I := I) (M := M) (S.family.metric (T : Real))
                (eigenFinset (I := I) (M := M)
                  (S.family.metric (T : Real)) 0 0 N) (V N r) 2)).coeff j‖ ≤
            TensorEigenIdx.lambda (I := I) (M := M) j * A + K) := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let Fs : Nat → Finset (TensorEigenIdx (I := I) (M := M) q 0 0) :=
    fun N => eigenFinset (I := I) (M := M) q 0 0 N
  let U : Nat → Real → TensorHs (I := I) (M := M) q 0 0 2 :=
    fun N r => scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N r) 2
  let R : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    fun N r j =>
      -TensorEigenIdx.lambda (I := I) (M := M) j * V N r j +
        (scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j
  have h0mem : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
  obtain ⟨B0, hB0⟩ := hlim.energy 0
  obtain ⟨B2, hB2⟩ := hlim.energy 2
  have h0mem : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
  have hB0_nonneg : 0 ≤ B0 :=
    (galerkinEnergy_nonneg (I := I) (M := M) (Fs 0) (V 0) 0 0).trans
      (by simpa only [Fs, q, Nat.cast_zero] using hB0 0 0 h0mem)
  have hcoord_sq (N : Nat) (r : Real) (hr : r ∈ Icc (0 : Real) tau)
      (j : TensorEigenIdx (I := I) (M := M) q 0 0) :
      (V N r j) ^ 2 ≤ B0 := by
    by_cases hj : j ∈ Fs N
    · have hterm :
          tensorSobolevWeight (I := I) (M := M) j 0 * (V N r j) ^ 2 ≤
            galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 r := by
        rw [galerkinEnergy]
        exact Finset.single_le_sum (fun k _ =>
          mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) k 0)
            (sq_nonneg _)) hj
      calc
        (V N r j) ^ 2 =
            tensorSobolevWeight (I := I) (M := M) j 0 * (V N r j) ^ 2 := by
              rw [tensorSobolevWeight_zero, one_mul]
        _ ≤ galerkinEnergy (I := I) (M := M) (Fs N) (V N) 0 r := hterm
        _ ≤ B0 := by simpa only [Fs, q, Nat.cast_zero] using hB0 N r hr
    · rw [hlim.support N r j (by simpa only [Fs, q] using hj)]
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hB0_nonneg
  have hcoord (N : Nat) (r : Real) (hr : r ∈ Icc (0 : Real) tau)
      (j : TensorEigenIdx (I := I) (M := M) q 0 0) :
      |V N r j| ≤ Real.sqrt B0 := by
    calc
      |V N r j| = Real.sqrt ((V N r j) ^ 2) :=
        (Real.sqrt_sq_eq_abs (V N r j)).symm
      _ ≤ Real.sqrt B0 := Real.sqrt_le_sqrt (hcoord_sq N r hr j)
  have hvec_norm (N : Nat) (r : Real) (hr : r ∈ Icc (0 : Real) tau) :
      ‖U N r‖ ≤ Real.sqrt B2 := by
    have hsq : ‖U N r‖ ^ 2 ≤ B2 := by
      rw [show ‖U N r‖ ^ 2 =
          ∑ j ∈ Fs N,
            tensorSobolevWeight (I := I) (M := M) j 2 * (V N r j) ^ 2 by
        exact galerkinVec_norm_sq (I := I) (M := M) q (Fs N) (V N r) 2]
      convert hB2 N r hr using 1
      norm_num [Fs, U, q, galerkinEnergy]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  obtain ⟨Kpert, hKpert⟩ := banach_steinhaus
    (g := fun r : Icc (0 : Real) tau =>
      scalarGalerkinPert (I := I) (M := M) S T r.1) (fun w => by
      have hwcont : ContinuousOn
          (fun r => scalarGalerkinPert (I := I) (M := M) S T r w)
          (Icc (0 : Real) tau) :=
        hlim.pert_cont.clm_apply continuousOn_const
      obtain ⟨rmax, _hrmax, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn (s := Icc (0 : Real) tau) ⟨0, h0mem⟩
          hwcont.norm
      exact ⟨‖scalarGalerkinPert (I := I) (M := M) S T rmax w‖,
        fun r => hmax r.2⟩)
  have hKpert_nonneg : 0 ≤ Kpert :=
    (norm_nonneg (scalarGalerkinPert (I := I) (M := M) S T (0 : Real))).trans
      (hKpert ⟨0, h0mem⟩)
  have hpert_norm (r : Real) (hr : r ∈ Icc (0 : Real) tau) :
      ‖scalarGalerkinPert (I := I) (M := M) S T r‖ ≤ Kpert := by
    exact hKpert ⟨r, hr⟩
  have hforce (N : Nat) (r : Real) (hr : r ∈ Icc (0 : Real) tau)
      (j : TensorEigenIdx (I := I) (M := M) q 0 0) :
      |(scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j| ≤
        Kpert * Real.sqrt B2 := by
    have hcoeff := abs_coeff_le_norm (I := I) (M := M) j
      (scalarGalerkinPert (I := I) (M := M) S T r (U N r))
    have hcoeff' :
        |(scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j| ≤
          ‖scalarGalerkinPert (I := I) (M := M) S T r (U N r)‖ := by
      simpa only [tensorSobolevWeight_zero, Real.sqrt_one, inv_one, one_mul]
        using hcoeff
    calc
      |(scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j|
          ≤ ‖scalarGalerkinPert (I := I) (M := M) S T r (U N r)‖ := hcoeff'
      _ ≤ ‖scalarGalerkinPert (I := I) (M := M) S T r‖ * ‖U N r‖ :=
        (scalarGalerkinPert (I := I) (M := M) S T r).le_opNorm (U N r)
      _ ≤ Kpert * Real.sqrt B2 :=
        mul_le_mul (hpert_norm r hr) (hvec_norm N r hr)
          (norm_nonneg _) hKpert_nonneg
  have hRcont (N : Nat)
      (j : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContinuousOn (fun r => R N r j) (Icc (0 : Real) tau) := by
    have hVcont : ContinuousOn (fun r => V N r j) (Icc (0 : Real) tau) := by
      by_cases hj : j ∈ Fs N
      · exact hlim.cont N j (by simpa only [Fs, q] using hj)
      · have hz : (fun r : Real => V N r j) = fun _ => 0 := by
          funext r
          exact hlim.support N r j (by simpa only [Fs, q] using hj)
        rw [hz]
        exact continuousOn_const
    have hUcont : ContinuousOn (U N) (Icc (0 : Real) tau) := by
      simpa only [U, Fs, q] using
        (scalarGalerkinVec_cont (I := I) (M := M) q (Fs N) (V N)
          (fun k hk => hlim.cont N k (by simpa only [Fs, q] using hk)))
    have hPcont : ContinuousOn
        (fun r => scalarGalerkinPert (I := I) (M := M) S T r (U N r))
        (Icc (0 : Real) tau) := hlim.pert_cont.clm_apply hUcont
    have hPc : ContinuousOn
        (fun r => (scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j)
        (Icc (0 : Real) tau) :=
      (coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
        (σ := (0 : Real)) j).continuous.comp_continuousOn
          (f := fun r => scalarGalerkinPert (I := I) (M := M) S T r (U N r)) hPcont
    have hdiag : ContinuousOn
        (fun r => -TensorEigenIdx.lambda (I := I) (M := M) j * V N r j)
        (Icc (0 : Real) tau) := continuousOn_const.mul hVcont
    have hfun : (fun r => R N r j) =
        ((fun r => -TensorEigenIdx.lambda (I := I) (M := M) j * V N r j) +
          fun r => (scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j) := by
      funext r
      with_unfolding_all
        rfl
    rw [hfun]
    exact hdiag.add hPc
  have hRbound (N : Nat) (r : Real) (hr : r ∈ Icc (0 : Real) tau)
      (j : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ‖R N r j‖ ≤
        TensorEigenIdx.lambda (I := I) (M := M) j * Real.sqrt B0 +
          Kpert * Real.sqrt B2 := by
    have hlam : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) j :=
      tensor_lambda_nonneg (I := I) (M := M) j
    calc
      ‖R N r j‖ =
          |-TensorEigenIdx.lambda (I := I) (M := M) j * V N r j +
            (scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j| := by
              simp only [Real.norm_eq_abs, R]
      _ ≤ |-TensorEigenIdx.lambda (I := I) (M := M) j * V N r j| +
            |(scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j| :=
          abs_add_le _ _
      _ = TensorEigenIdx.lambda (I := I) (M := M) j * |V N r j| +
            |(scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hlam]
      _ ≤ TensorEigenIdx.lambda (I := I) (M := M) j * Real.sqrt B0 +
            Kpert * Real.sqrt B2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hcoord N r hr j) hlam)
            (hforce N r hr j)
  exact ⟨Real.sqrt B0, Kpert * Real.sqrt B2, Real.sqrt_nonneg _,
    mul_nonneg hKpert_nonneg (Real.sqrt_nonneg _), hRcont, hRbound⟩

theorem galerkinLim_mode_ftc
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (t : Real) (ht : t ∈ Icc (0 : Real) tau)
    (i : TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) :
    ulim t i =
      tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0)
          (SmoothCcTensor.toL2 u0) i +
        ∫ r in (0 : Real)..t, (galerkinLimVelocity hτ.le hlim r).coeff i := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let Fs : Nat → Finset (TensorEigenIdx (I := I) (M := M) q 0 0) :=
    fun N => eigenFinset (I := I) (M := M) q 0 0 N
  let U : Nat → Real → TensorHs (I := I) (M := M) q 0 0 2 :=
    fun N r => scalarGalerkinVec (I := I) (M := M) q (Fs N) (V N r) 2
  let R : Nat → Real → TensorEigenIdx (I := I) (M := M) q 0 0 → Real :=
    fun N r j =>
      -TensorEigenIdx.lambda (I := I) (M := M) j * V N r j +
        (scalarGalerkinPert (I := I) (M := M) S T r (U N r)).coeff j
  obtain ⟨A, K, hA0, hK0, hRcont, hRbound⟩ :=
    conjGalerkinSubseq_mode_rhs_bounds hτ hlim
  have hsub : Ι (0 : Real) t ⊆ Icc (0 : Real) tau := by
    intro r hr
    rw [uIoc_of_le ht.1] at hr
    exact ⟨hr.1.le, hr.2.trans ht.2⟩
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun r => R (phi n) r i)
        (volume.restrict (Ι (0 : Real) t)) := by
    filter_upwards with n
    exact ((hRcont (phi n) i).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᶠ n in atTop, ∀ᵐ r ∂volume, r ∈ Ι (0 : Real) t →
      ‖R (phi n) r i‖ ≤
        TensorEigenIdx.lambda (I := I) (M := M) i * A + K := by
    filter_upwards with n
    filter_upwards with r
    intro hr
    exact hRbound (phi n) r (hsub hr) i
  have hbound_int : IntervalIntegrable
      (fun _ : Real =>
        TensorEigenIdx.lambda (I := I) (M := M) i * A + K) volume 0 t :=
    continuousOn_const.intervalIntegrable
  have hpoint : ∀ᵐ r ∂volume, r ∈ Ι (0 : Real) t →
      Tendsto (fun n => R (phi n) r i) atTop
        (𝓝 ((galerkinLimVelocity hτ.le hlim r).coeff i)) := by
    filter_upwards with r
    intro hr
    have hrIcc : r ∈ Icc (0 : Real) tau := hsub hr
    have hVlim : Tendsto (fun n => V (phi n) r i) atTop (𝓝 (ulim r i)) :=
      (hlim.convergence i).tendsto_at hrIcc
    have hUlim : Tendsto (fun n => U (phi n) r) atTop
        (𝓝 (galerkinLimHs hlim 2 r hrIcc)) := by
      have hraw := galerkinLim_tendsto hlim 2 r hrIcc
      let e2 : TensorHs (I := I) (M := M) q 0 0 ((2 : Nat) : Real) ≃ₗᵢ[ℝ]
          TensorHs (I := I) (M := M) q 0 0 2 :=
        TensorHs.castEquiv (I := I) (M := M)
          (g := q) (r := 0) (s := 0) (by norm_num)
      have hcast := (e2.continuous.tendsto
        (galerkinLimHs hlim 2 r hrIcc)).comp hraw
      have hseq :
          (e2 ∘ fun n => scalarGalerkinVec (I := I) (M := M) q
            (Fs (phi n)) (V (phi n) r) ((2 : Nat) : Real)) =
            fun n => U (phi n) r := by
        funext n
        apply TensorHs.ext
        funext j
        simp only [Function.comp_apply, e2, TensorHs.castEquiv_coeff, U,
          scalarGalerkinVec_coeff]
      have hlimit : e2 (galerkinLimHs hlim 2 r hrIcc) =
          (galerkinLimHs hlim 2 r hrIcc :
            TensorHs (I := I) (M := M) q 0 0 2) := by
        apply TensorHs.ext
        funext j
        simp only [e2, TensorHs.castEquiv_coeff, galerkinLimHs]
      rw [hseq, hlimit] at hcast
      exact hcast
    have hPlim : Tendsto
        (fun n => scalarGalerkinPert (I := I) (M := M) S T r (U (phi n) r)) atTop
        (𝓝 (scalarGalerkinPert (I := I) (M := M) S T r
          (galerkinLimHs hlim 2 r hrIcc))) :=
      ((scalarGalerkinPert (I := I) (M := M) S T r).continuous.tendsto _).comp hUlim
    have hPclim : Tendsto
        (fun n => (scalarGalerkinPert (I := I) (M := M) S T r
          (U (phi n) r)).coeff i) atTop
        (𝓝 ((scalarGalerkinPert (I := I) (M := M) S T r
          (galerkinLimHs hlim 2 r hrIcc)).coeff i)) :=
      (((coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
        (σ := (0 : Real)) i).continuous.tendsto _).comp hPlim :)
    have hdiag : Tendsto
        (fun n => -TensorEigenIdx.lambda (I := I) (M := M) i * V (phi n) r i)
        atTop (𝓝 (-TensorEigenIdx.lambda (I := I) (M := M) i * ulim r i)) :=
      tendsto_const_nhds.mul hVlim
    have hsum := hdiag.add hPclim
    simpa only [R, galerkinLimVelocity_coeff hτ.le hlim r hrIcc] using hsum
  have hInt : Tendsto (fun n => ∫ r in (0 : Real)..t, R (phi n) r i) atTop
      (𝓝 (∫ r in (0 : Real)..t, (galerkinLimVelocity hτ.le hlim r).coeff i)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : Real =>
        TensorEigenIdx.lambda (I := I) (M := M) i * A + K)
      hmeas hbound hbound_int hpoint
  have hFs : Tendsto (fun n => Fs (phi n)) atTop atTop := by
    have hbase : Tendsto Fs atTop atTop := by
      simpa only [Fs] using eigenFinset_tendsto (I := I) (M := M) q 0 0
    exact hbase.comp hlim.mono.tendsto_atTop
  have hi : ∀ᶠ n in atTop, i ∈ Fs (phi n) := by
    have hsingle : ∀ᶠ n in atTop,
        ({i} : Finset (TensorEigenIdx (I := I) (M := M) q 0 0)) ⊆ Fs (phi n) :=
      hFs.eventually_ge_atTop {i}
    filter_upwards [hsingle] with n hn
    exact hn (Finset.mem_singleton_self i)
  have hfinite : ∀ᶠ n in atTop,
      V (phi n) t i =
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
            (SmoothCcTensor.toL2 u0) i +
          ∫ r in (0 : Real)..t, R (phi n) r i := by
    filter_upwards [hi] with n hin
    have hftc := ode_right_ftc
      (hlim.cont (phi n) i (by simpa only [Fs, q] using hin))
      (fun r hr => by
        simpa only [R, U, Fs, q] using
          hlim.deriv (phi n) r hr i (by simpa only [Fs, q] using hin))
      (hRcont (phi n) i) t ht
    rw [hlim.initial (phi n) i (by simpa only [Fs, q] using hin)] at hftc
    simpa only [q] using hftc
  have hleft : Tendsto (fun n => V (phi n) t i) atTop (𝓝 (ulim t i)) :=
    (hlim.convergence i).tendsto_at ht
  have hright : Tendsto
      (fun n =>
        tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
            (SmoothCcTensor.toL2 u0) i +
          ∫ r in (0 : Real)..t, R (phi n) r i) atTop
      (𝓝 (tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
          (SmoothCcTensor.toL2 u0) i +
        ∫ r in (0 : Real)..t, (galerkinLimVelocity hτ.le hlim r).coeff i)) :=
    tendsto_const_nhds.add hInt
  have hright' : Tendsto (fun n => V (phi n) t i) atTop
      (𝓝 (tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
          (SmoothCcTensor.toL2 u0) i +
        ∫ r in (0 : Real)..t, (galerkinLimVelocity hτ.le hlim r).coeff i)) :=
    hright.congr' (by
      filter_upwards [hfinite] with n hn
      exact hn.symm)
  simpa only [q] using tendsto_nhds_unique hleft hright'

theorem galerkinLim_mode_deriv
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    {t : Real} (ht : t ∈ Ioo (0 : Real) tau)
    (i : TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) :
    HasDerivAt (fun r : Real => ulim r i)
      ((galerkinLimVelocity hτ.le hlim t).coeff i) t := by
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let c : Real := tensorL2Coeff (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
    (SmoothCcTensor.toL2 u0) i
  let f : Real → Real := fun r => (galerkinLimVelocity hτ.le hlim r).coeff i
  have hfIcc : ContinuousOn f (Icc (0 : Real) tau) := by
    exact (coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (σ := (0 : Real)) i).continuous.comp_continuousOn
        (galerkinLimVelocity_cont hτ.le hlim)
  have hfIoo : ContinuousOn f (Ioo (0 : Real) tau) :=
    hfIcc.mono Ioo_subset_Icc_self
  have hfAt : ContinuousAt f t :=
    hfIoo.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hsub : Icc (0 : Real) t ⊆ Icc (0 : Real) tau :=
    Icc_subset_Icc le_rfl ht.2.le
  have hfInt : IntervalIntegrable f volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hfIcc.mono hsub)
  have hfMeas : StronglyMeasurableAtFilter f (nhds t) volume :=
    hfIoo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hprim : HasDerivAt (fun r : Real => ∫ s in (0 : Real)..r, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right hfInt hfMeas hfAt
  have hsum : HasDerivAt
      (fun r : Real => c + ∫ s in (0 : Real)..r, f s) (f t) t :=
    hprim.const_add c
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  simpa only [c, f, q] using galerkinLim_mode_ftc hτ hlim r hr i

theorem galerkinLim_mode_c1
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (i : TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) :
    ContDiffOn Real 1 (fun t : Real ↦ ulim t i) (Ioo (0 : Real) tau) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (galerkinLim_mode_deriv hτ hlim ht i).differentiableAt.differentiableWithinAt
  · simp only [WithTop.zero_ne_top, false_implies]
  · rw [contDiffOn_zero]
    have hvel : ContinuousOn
        (fun t : Real ↦ (galerkinLimVelocity hτ.le hlim t).coeff i)
        (Ioo (0 : Real) tau) := by
      exact ((coeffCLM (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0)
        (σ := (0 : Real)) i).continuous.comp_continuousOn
          (galerkinLimVelocity_cont hτ.le hlim)).mono Ioo_subset_Icc_self
    exact hvel.congr fun t ht ↦ (galerkinLim_mode_deriv hτ hlim ht i).deriv

theorem galerkinLim_ftc
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
    tensorHsInclusion (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0)
        (show (0 : Real) ≤ 2 by norm_num) (galerkinLimExt hτ.le hlim 2 t) =
      ccTensorToHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 u0 +
        ∫ r in (0 : Real)..t, galerkinLimVelocity hτ.le hlim r := by
  apply TensorHs.ext
  funext i
  have h0mem : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
  have hInt : IntervalIntegrable (galerkinLimVelocity hτ.le hlim) volume 0 t :=
    ((galerkinLimVelocity_cont hτ.le hlim).mono
      (uIcc_subset_Icc h0mem ht)).intervalIntegrable
  have hmap := ContinuousLinearMap.intervalIntegral_comp_comm
    (coeffCLM (I := I) (M := M) (g := S.family.metric (T : Real))
      (r := 0) (s := 0) (σ := (0 : Real)) i) hInt
  change (∫ r in (0 : Real)..t, (galerkinLimVelocity hτ.le hlim r).coeff i) =
    (∫ r in (0 : Real)..t, galerkinLimVelocity hτ.le hlim r).coeff i at hmap
  simp only [tensorHsInclusion_coeff_apply,
    galerkinLimExt_mem hτ.le hlim 2 ht, galerkinLimHs,
    TensorHs.add_coeff, ccTensorToHs_coeff]
  rw [galerkinLim_mode_ftc hτ hlim t ht i, hmap]

theorem galerkinLimExt_deriv
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ m : Nat, ∃ w : Real →
          TensorHs (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0 (m : Real),
        Continuous w ∧
          (∀ t ∈ Icc (0 : Real) tau',
            tensorHsInclusion (I := I) (M := M)
                (g := S.family.metric (T : Real)) (r := 0) (s := 0)
                (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
              galerkinLimVelocity hτ.le hlim t) ∧
          (∀ t ∈ Icc (0 : Real) tau',
            w t = galerkinLimVelocityCan hτ.le hlim m t) ∧
          ∀ t ∈ Ioo (0 : Real) tau',
            HasDerivAt (galerkinLimExt hτ.le hlim m) (w t) t := by
  classical
  obtain ⟨tau', htau', htau'_tau, hlift⟩ :=
    galerkinLimVelocity_lift (I := I) (M := M) hS hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro m
  obtain ⟨w₀, hw₀, hw₀_eq, hw₀_can⟩ := hlift m
  let w : Real → TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
    Set.IccExtend htau'.le w₀
  have hw : Continuous w := by
    simpa only [w] using Continuous.Icc_extend' hw₀
  have hw_mem (t : Real) (ht : t ∈ Icc (0 : Real) tau') :
      w t = w₀ ⟨t, ht⟩ := by
    simpa only [w] using Set.IccExtend_of_mem htau'.le w₀ ht
  have hw_eq (t : Real) (ht : t ∈ Icc (0 : Real) tau') :
      tensorHsInclusion (I := I) (M := M)
          (g := S.family.metric (T : Real)) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
        galerkinLimVelocity hτ.le hlim t := by
    rw [hw_mem t ht]
    exact hw₀_eq ⟨t, ht⟩
  have hw_can (t : Real) (ht : t ∈ Icc (0 : Real) tau') :
      w t = galerkinLimVelocityCan hτ.le hlim m t := by
    rw [hw_mem t ht]
    exact hw₀_can ⟨t, ht⟩
  refine ⟨w, hw, hw_eq, hw_can, ?_⟩
  have h0Small : (0 : Real) ∈ Icc (0 : Real) tau' :=
    ⟨le_rfl, htau'.le⟩
  have h0Tau : (0 : Real) ∈ Icc (0 : Real) tau :=
    ⟨le_rfl, hτ.le⟩
  have hsubTau : Icc (0 : Real) tau' ⊆ Icc (0 : Real) tau :=
    Icc_subset_Icc le_rfl htau'_tau
  have hftc (r : Real) (hr : r ∈ Icc (0 : Real) tau') :
      galerkinLimExt hτ.le hlim m r =
        galerkinLimExt hτ.le hlim m 0 + ∫ s in (0 : Real)..r, w s := by
    apply TensorHs.ext
    funext i
    have hrTau : r ∈ Icc (0 : Real) tau := hsubTau hr
    have hInt : IntervalIntegrable w volume 0 r :=
      hw.intervalIntegrable _ _
    have hmap := ContinuousLinearMap.intervalIntegral_comp_comm
      (coeffCLM (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0)
        (σ := (m : Real)) i) hInt
    change (∫ s in (0 : Real)..r, (w s).coeff i) =
      (∫ s in (0 : Real)..r, w s).coeff i at hmap
    have hIntEq :
        (∫ s in (0 : Real)..r, (w s).coeff i) =
          ∫ s in (0 : Real)..r, (galerkinLimVelocity hτ.le hlim s).coeff i := by
      refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
      have hsSmall : s ∈ Icc (0 : Real) tau' :=
        (uIcc_subset_Icc h0Small hr) hs
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 0 => v.coeff i)
        (hw_eq s hsSmall)
      simpa only [tensorHsInclusion_coeff_apply] using hi
    simp only [galerkinLimExt_mem hτ.le hlim m hrTau,
      galerkinLimExt_mem hτ.le hlim m h0Tau, galerkinLimHs,
      TensorHs.add_coeff]
    rw [galerkinLim_mode_ftc hτ hlim r hrTau i, hlim.lim_initial i,
      ← hmap, hIntEq]
  intro t ht
  have hwIoo : ContinuousOn w (Ioo (0 : Real) tau') := hw.continuousOn
  have hwAt : ContinuousAt w t := hw.continuousAt
  have hwInt : IntervalIntegrable w volume 0 t :=
    hw.intervalIntegrable _ _
  have hwMeas : StronglyMeasurableAtFilter w (nhds t) volume :=
    hwIoo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hprim : HasDerivAt
      (fun r : Real => ∫ s in (0 : Real)..r, w s) (w t) t :=
    intervalIntegral.integral_hasDerivAt_right hwInt hwMeas hwAt
  have hsum : HasDerivAt
      (fun r : Real => galerkinLimExt hτ.le hlim m 0 +
        ∫ s in (0 : Real)..r, w s) (w t) t :=
    hprim.const_add (galerkinLimExt hτ.le hlim m 0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact hftc r hr

theorem galerkinLimExt_ode
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ m : Nat, ∀ t ∈ Ioo (0 : Real) tau',
        HasDerivAt (galerkinLimExt hτ.le hlim m)
          (galerkinLimVelocityCan hτ.le hlim m t) t := by
  obtain ⟨tau', htau', htau'_tau, hd⟩ :=
    galerkinLimExt_deriv (I := I) (M := M) hS hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro m t ht
  obtain ⟨w, _hw, _hw0, hwCan, hwDeriv⟩ := hd m
  have h := hwDeriv t ht
  rw [hwCan t ⟨ht.1.le, ht.2.le⟩] at h
  exact h

theorem galerkinLimExt_smooth
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ m : Nat, ContDiffOn Real ∞
        (galerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau') := by
  classical
  obtain ⟨tauO, htauO, htauO_tau, hode⟩ :=
    galerkinLimExt_ode (I := I) (M := M) hS hτ hlim
  obtain ⟨tauA, htauA, _htauA_one, hregA, hLap⟩ :=
    lapDiffHs_dyn_fin (I := I) (M := M) S.family.metric hS.smoothMetric T
  let tau' : Real := min tauO tauA
  have htau' : 0 < tau' := by
    simpa only [tau'] using lt_min htauO htauA
  have htau'_O : tau' ≤ tauO := by
    exact min_le_left _ _
  have htau'_A : tau' ≤ tauA := by
    exact min_le_right _ _
  have htau'_tau : tau' ≤ tau := htau'_O.trans htauO_tau
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s =>
    conjCoeff (I := I) (M := M) S ((T : Real) - s)
  have hback : Ioo (0 : Real) tau' ⊆
      {s : Real | (T : Real) - s ∈ D.regular} := by
    intro s hs
    exact hregA s ⟨hs.1.le, hs.2.le.trans htau'_A⟩
  have hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ Ioo (0 : Real) tau') := by
    with_unfolding_all
      change ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
        (conjCoeffRev (I := I) (M := M) S (T : Real))
        ((Set.univ : Set M) ×ˢ Ioo (0 : Real) tau')
    exact (conjCoeff_rev (I := I) S hS T).mono
      (Set.prod_mono (Set.Subset.rfl) hback)
  have hfin : ∀ k : Nat, ∀ m : Nat, ContDiffOn Real k
      (galerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau') := by
    intro k
    induction k with
    | zero =>
        intro m
        apply contDiffOn_zero.mpr
        exact (galerkinLimExt_cont hτ.le hlim m).continuousOn
    | succ k ih =>
        have hvel (m : Nat) : ContDiffOn Real k
            (galerkinLimVelocityCan hτ.le hlim m) (Ioo (0 : Real) tau') := by
          let e := TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by norm_num : (((m + 1) + 2 : Nat) : Real) =
              ((m + 1 : Nat) : Real) + 2)
          let U : Real → TensorHs (I := I) (M := M) q 0 0
              (((m + 1 : Nat) : Real) + 2) := fun t =>
            e (galerkinLimExt hτ.le hlim ((m + 1) + 2) t)
          have hU : ContDiffOn Real k U (Ioo (0 : Real) tau') := by
            have hraw := e.contDiff.comp_contDiffOn (ih ((m + 1) + 2))
            have hfun : e ∘ galerkinLimExt hτ.le hlim ((m + 1) + 2) = U := by
              funext t
              rfl
            rw [← hfun]
            exact hraw
          let Jm := tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by norm_num : ((m + 1 : Nat) : Real) ≤
              ((m + 1 : Nat) : Real) + 2)
          let Um : Real → TensorHs (I := I) (M := M) q 0 0
              ((m + 1 : Nat) : Real) := fun t => Jm (U t)
          have hUm : ContDiffOn Real k Um (Ioo (0 : Real) tau') := by
            have hraw := Jm.contDiff.comp_contDiffOn hU
            have hfun : Jm ∘ U = Um := by
              funext t
              rfl
            rw [← hfun]
            exact hraw
          have hfixed : ContDiffOn Real k
              (fun t => tensorScaleLaplacian (I := I) (M := M)
                (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) (U t))
              (Ioo (0 : Real) tau') := by
            let A := tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real)
            have hraw := A.contDiff.comp_contDiffOn hU
            have hfun : A ∘ U = fun t => A (U t) := by
              funext t
              rfl
            rw [← hfun]
            exact hraw
          have hdiff : ContDiffOn Real k
              (fun t => lapDiffHs (I := I) (M := M) q
                (S.family.metric ((T : Real) - t)) (m + 1) (U t))
              (Ioo (0 : Real) tau') := by
            simpa only [q] using
              hLap tau' htau' htau'_A (m + 1) k U hU
          have hpot : ContDiffOn Real k
              (fun t => scalarPotHs (I := I) (M := M) q
                (zeta t) (m + 1) (Um t))
              (Ioo (0 : Real) tau') :=
            scalarPot_dyn_fin (I := I) (M := M) q zeta isOpen_Ioo hzeta
              (m + 1) k Um hUm
          have hvhs : ContDiffOn Real k
              (galerkinLimVelocityHs hτ.le hlim (m + 1)) (Ioo (0 : Real) tau') := by
            have hraw := (hfixed.add hdiff).add hpot
            with_unfolding_all
              change ContDiffOn Real k
                (galerkinLimVelocityHs hτ.le hlim (m + 1))
                (Ioo (0 : Real) tau') at hraw
            exact hraw
          let Jvel := tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by exact_mod_cast Nat.le_succ m :
              (m : Real) ≤ ((m + 1 : Nat) : Real))
          have hcan : ContDiffOn Real k
              (fun t => Jvel (galerkinLimVelocityHs hτ.le hlim (m + 1) t))
              (Ioo (0 : Real) tau') := by
            have hraw := Jvel.contDiff.comp_contDiffOn hvhs
            have hfun : Jvel ∘ galerkinLimVelocityHs hτ.le hlim (m + 1) =
                fun t => Jvel (galerkinLimVelocityHs hτ.le hlim (m + 1) t) := by
              funext t
              rfl
            rw [← hfun]
            exact hraw
          with_unfolding_all
            exact hcan
        intro m
        have hdiff : DifferentiableOn Real (galerkinLimExt hτ.le hlim m)
            (Ioo (0 : Real) tau') := by
          intro t ht
          exact (hode m t ⟨ht.1, ht.2.trans_le htau'_O⟩).differentiableAt
            |>.differentiableWithinAt
        have hderiv_cd : ContDiffOn Real k
            (deriv (galerkinLimExt hτ.le hlim m)) (Ioo (0 : Real) tau') := by
          refine (hvel m).congr ?_
          intro t ht
          exact (hode m t ⟨ht.1, ht.2.trans_le htau'_O⟩).deriv
        simp only [Nat.cast_add, Nat.cast_one]
        rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨hdiff, ?_, hderiv_cd⟩
        intro hk
        norm_num at hk
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro m
  rw [contDiffOn_infty]
  intro k
  exact hfin k m

theorem scalar_galerkin_limit
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ u : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0) 0 tau,
      timeH1.trace0 _ tau u =
          ccTensorToHs (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0 u0 ∧
      (∀ t : Icc (0 : Real) tau,
        u.toFun t =
          tensorHsInclusion (I := I) (M := M)
            (g := S.family.metric (T : Real)) (r := 0) (s := 0)
            (show (0 : Real) ≤ 2 by norm_num)
            (galerkinLimExt hτ.le hlim 2 t)) ∧
      timeH1.timeDeriv _ tau u =
        ofContinuousOn (galerkinLimVelocity_cont hτ.le hlim) := by
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let v : timeL2
      (TensorHs (I := I) (M := M) q 0 0 0) tau :=
    ofContinuousOn (galerkinLimVelocity_cont hτ.le hlim)
  let initial : TensorHs (I := I) (M := M) q 0 0 0 :=
    ccTensorToHs (I := I) (M := M) q 0 0 u0
  let u : MaximalRegularitySolutionSpace (I := I) (M := M)
      (g := q) (r := 0) (s := 0) 0 tau :=
    timeH1.mk initial v
  refine ⟨u, ?_, ?_, ?_⟩
  · simp only [u, initial, q, timeH1.trace0_mk]
  · intro t
    have h0mem : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
    have hrep :
        (v : Real → TensorHs (I := I) (M := M) q 0 0 0) =ᵐ[timeMeasure tau]
          galerkinLimVelocity hτ.le hlim := by
      simpa only [v, q] using
        (coeFn_ofContinuousOn (galerkinLimVelocity_cont hτ.le hlim))
    have hrepVol : ∀ᵐ s ∂volume, s ∈ Icc (0 : Real) tau →
        v s = galerkinLimVelocity hτ.le hlim s :=
      (ae_restrict_iff' measurableSet_Icc).1 hrep
    have hintEq :
        (∫ s in (0 : Real)..(t : Real), v s) =
          ∫ s in (0 : Real)..(t : Real), galerkinLimVelocity hτ.le hlim s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hrepVol] with s hs hsI
      exact hs ((Set.uIoc_subset_uIcc).trans
        (uIcc_subset_Icc h0mem t.2) hsI)
    simp only [u, timeH1.toFun_apply, timeH1.initial_mk,
      timeH1.deriv_mk]
    rw [hintEq]
    simpa only [initial, q] using (galerkinLim_ftc hτ hlim t t.2).symm
  · simp only [u, v, q, timeH1.timeDeriv_mk]

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Strong.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Classical.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
   sq_unit_eval_le)
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.RicciFlow.Evolution.Volume

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem rev_gram_smooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T : Real) {U : Set Real}
    (hU : Set.MapsTo (fun r : Real => T - r) U D.regular)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric p.1)
          x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  change ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun p : Real × M =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric p.1)
        x₀ p.2 i j) (U ×ˢ e.baseSet)
  have hframe :
      IsLocalFrameOn I E ∞ (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
  have hrev : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M => (T - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmap : Set.MapsTo (fun p : Real × M => (T - p.1, p.2))
      (U ×ˢ e.baseSet) (D.regular ×ˢ e.baseSet) := by
    intro p hp
    exact ⟨hU hp.1, hp.2⟩
  have hcomp : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      ((fun q : Real × M =>
        (S.family.metric q.1).inner q.2
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i q.2)
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j q.2)) ∘
        fun p : Real × M => (T - p.1, p.2)) (U ×ˢ e.baseSet) :=
    (hS.smoothMetric.frameCompSmooth
      (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) hframe i j).comp hrev.contMDiffOn hmap
  refine hcomp.congr ?_
  intro p hp
  have hx : p.2 ∈ e.baseSet := hp.2
  simp only [Function.comp_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, reverse_metric]
  rw [e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx,
    e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx]
  have hbasis (k : Fin (Module.finrank Real E)) :
      e.basisAt (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx k = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k p.2 := by
    unfold Bundle.Trivialization.basisAt DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
    rw [Module.Basis.map_apply]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
  rw [hbasis i, hbasis j]
  have hmetric : (flowG (I := I) S).metric (T - p.1) =
      S.family.metric (T - p.1) := by
    rfl
  rw [hmetric]

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem rev_trace_eq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T s : Real)
    (hs : T - s ∈ D.regular) (x : M) :
    traceTimeDerivMetricAt (I := I)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T) s x =
        (2 : Real) * S.scalar (T - s) x := by
  classical
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  let Ric : RicciTensorField (I := I) (M := M) Real := fun r y X Y =>
    -S.ricciAt (T - r) y (vec2 (I := I) X Y)
  let scalar : Real → M → Real := fun r y => -S.scalar (T - r) y
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hEq : MetricVariationEquationDerivAt (I := I) G Ric s := by
    intro y X Y
    have hcomp := (metricDerivAt (I := I) S hS ⟨T - s, hs⟩ y X Y).comp s hsub
    have hfun : ((fun r : Real => (S.family.metric r).inner y X Y) ∘
        fun r : Real => T - r) = fun r : Real => (G.metric r).inner y X Y := by
      funext r
      rfl
    rw [hfun] at hcomp
    simpa [Ric] using hcomp
  have hScalar : scalarRealizesRicciTraceInFrame (I := I)
      (scalar s) (Ric s)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric s))
      (volumeTraceFrame (I := I) (M := M)) := by
    intro y
    have hy : y ∈ (trivializationAt E (TangentSpace I) y).baseSet := by
      exact mem_baseSet_trivializationAt E (TangentSpace I) y
    let b := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) y hy
    have hinv : MetricInverseInBasis (I := I) (G.metric s) y b
        (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j) := by
      simpa only [b] using
        chartInvGram_inverse (I := I) (G.metric s) y hy
    have htrace := metricTracePair0SAt_eq_sum_basis
      (I := I) (G.metric s) b
      (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j)
      hinv (S.ricciAt (T - s) y)
    change -S.scalar (T - s) y =
      ∑ i : Fin (Module.finrank Real E),
        ∑ j : Fin (Module.finrank Real E),
          ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric s) y y)⁻¹) i j *
            (-S.ricciAt (T - s) y
              (vec2 (I := I) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) y i y)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) y j y)))
    rw [S.scalar_eq_metricTrace]
    change -metricTracePair0SAt (I := I) (G.metric s)
      (S.ricciAt (T - s) y) = _
    rw [htrace]
    simp only [b, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chartInvGramMatrix]
    ring
  have htrace :=
    traceTimeDerivMetricAt_eq_neg_two_scalar_of_metricDeriv
      (I := I) (M := M) G Ric scalar hEq hScalar x
  change traceTimeDerivMetricAt (I := I) G s x = _
  rw [htrace]
  dsimp only [scalar]
  ring

omit [BoundarylessManifold I M] [NeZero (Module.finrank Real E)] in
theorem heatpot_mass_deriv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {tau : Real} (htau : 0 ≤ tau) {u : Real → M → Real}
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau htau)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun r x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
      u)
    {s : Real} (hs : s ∈ Set.Ioo (0 : Real) tau)
    (hTs : (T : Real) - s ∈ D.regular) :
    HasDerivAt
      (fun r : Real =>
        ∫ x, u r x ∂(volumeMeasureFamily (I := I) (M := M)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)) r))
      0 s := by
  classical
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)
  let U : Set Real := Set.Ioo (0 : Real) tau ∩
    (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hsub_cont : Continuous (fun r : Real => (T : Real) - r) :=
    continuous_const.sub continuous_id
  have hUopen : IsOpen U :=
    isOpen_Ioo.inter (D.regular_isOpen.preimage hsub_cont)
  have hsU : s ∈ U := ⟨hs, hTs⟩
  have hUmap : Set.MapsTo (fun r : Real => (T : Real) - r) U D.regular := by
    intro r hr
    exact hr.2
  have hgram (x₀ : M) (i j : Fin (Module.finrank Real E)) :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    simpa only [G] using
      rev_gram_smooth (I := I) (M := M) hS (T : Real) hUmap x₀ i j
  have hu_joint : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => u p.1 p.2) (U ×ˢ Set.univ) :=
    hu.jointSmooth.mono (Set.prod_mono Set.inter_subset_left Set.Subset.rfl)
  have hvariation :
      HasDerivAt
        (fun r : Real => ∫ x, u r x ∂(volumeMeasureFamily (I := I) (M := M) G r))
        (∫ x, (deriv (fun r : Real => u r x) s +
              (1 / 2 : Real) * traceTimeDerivMetricAt (I := I) G s x * u s x)
            ∂(volumeMeasureFamily (I := I) (M := M) G s)) s := by
    simpa [volumeMeasureFamily, traceTimeDerivMetricAt] using
      (first_var_joint (I := I) (M := M) hUopen hsU hgram hu_joint)
  have hu_smooth : ContMDiff I 𝓘(Real, Real) ∞ (u s) :=
    hu.sliceSmooth s ⟨hs.1.le, hs.2.le⟩
  have hgreen :=
    integral_smul_laplacian_sub_eq_zero_family
      (I := I) (M := M) (fun r : Real => G.metric r)
      (f := fun _ : M => (1 : Real)) (h := u s)
      contMDiff_const hu_smooth s
  have hlap :
      ∫ x, ΔG (I := I) (G.metric s) ⟨_, hu_smooth⟩ x
        ∂(volumeMeasureFamily (I := I) (M := M) G s) = 0 := by
    have hconst (x : M) :
        ΔG (I := I) (G.metric s) ⟨fun _ : M => (1 : Real), contMDiff_const⟩ x = 0 := by
      convert Δ_g_const (I := I) (G.metric s) 1 x
      rfl
    simp only [one_mul, hconst, mul_zero, sub_zero] at hgreen
    change
      (∫ (x : M), ΔG (I := I) (G.metric s) ⟨u s, hu_smooth⟩ x
        ∂(riemannianMeasureFamily (I := I) (M := M) (fun r => G.metric r) s)) = 0
    exact hgreen
  have hmass :
      ∫ x, (deriv (fun r : Real => u r x) s +
            (1 / 2 : Real) * traceTimeDerivMetricAt (I := I) G s x * u s x)
          ∂(volumeMeasureFamily (I := I) (M := M) G s) = 0 := by
    calc
      _ = ∫ x, ΔG (I := I) (G.metric s) ⟨_, hu_smooth⟩ x
            ∂(volumeMeasureFamily (I := I) (M := M) G s) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [(hu.equation s hs x).deriv]
          rw [rev_trace_eq (I := I) (M := M) hS (T : Real) s hTs x]
          rw [laplacianAt_eq_delta (I := I) (M := M) G s hu_smooth (by rfl) x]
          simp only [conjCoeff_apply]
          ring
      _ = 0 := hlap
  change HasDerivAt
    (fun r : Real => ∫ x, u r x ∂(volumeMeasureFamily (I := I) (M := M) G r)) 0 s
  exact hvariation.congr_deriv hmass

omit [BoundarylessManifold I M] [NeZero (Module.finrank Real E)] in
theorem heatpot_mass_eq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {tau : Real} (htau : 0 < tau) {u : Real → M → Real}
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau htau.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun r x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
      u) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ tau ∧
      DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
        (RealTimeInterval.closed 0 tau' htau'.le)
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
        (fun r x =>
          (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
        u ∧
      ∀ s ∈ Set.Icc (0 : Real) tau',
        (∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)) s)) =
        ∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)) 0) := by
  classical
  let W : Set Real := (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hsub_cont : Continuous (fun r : Real => (T : Real) - r) :=
    continuous_const.sub continuous_id
  have hWopen : IsOpen W := D.regular_isOpen.preimage hsub_cont
  have h0W : (0 : Real) ∈ W := by
    change (T : Real) - 0 ∈ D.regular
    simpa only [sub_zero] using T.2
  obtain ⟨l, w, h0lw, hlw⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hWopen.mem_nhds h0W)
  let tau' : Real := min tau (w / 2)
  have htau' : 0 < tau' := by
    simpa only [tau'] using lt_min htau (half_pos h0lw.2)
  have htau'_tau : tau' ≤ tau := min_le_left _ _
  have hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tau') D.regular := by
    intro r hr
    apply hlw
    refine ⟨h0lw.1.trans_le hr.1, ?_⟩
    exact lt_of_le_of_lt (hr.2.trans (min_le_right tau (w / 2)))
      (half_lt_self h0lw.2)
  have hu' := hu.mono
    (D' := RealTimeInterval.closed 0 tau' htau'.le)
    (Set.Icc_subset_Icc le_rfl htau'_tau)
    (Set.Ioo_subset_Ioo le_rfl htau'_tau)
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)
  let mass : Real → Real := fun s =>
    ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s)
  have hmass_cont : ContinuousOn mass (Set.Icc (0 : Real) tau') := by
    have hgram (x₀ : M) (i j : Fin (Module.finrank Real E)) :
        ContinuousOn
          (fun p : Real × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) x₀ p.2 i j)
          (Set.Icc (0 : Real) tau' ×ˢ
            (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      exact (rev_gram_smooth (I := I) (M := M) hS (T : Real) hmap x₀ i j).continuousOn
    simpa only [mass, volumeMeasureFamily, metricFamilyForMeasure] using
      (integral_family_cont (I := I) (M := M) isCompact_Icc hgram hu'.jointCont)
  have hderiv (r : Real) (hr : r ∈ Set.Ioo (0 : Real) tau') :
      HasDerivAt mass 0 r := by
    have hTr : (T : Real) - r ∈ D.regular := hmap ⟨hr.1.le, hr.2.le⟩
    simpa only [mass, G] using
      heatpot_mass_deriv (I := I) (M := M) S hS T htau'.le hu' hr hTr
  have hdiff : DifferentiableOn Real mass (Set.Ioo (0 : Real) tau') := by
    intro r hr
    exact (hderiv r hr).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv mass) 0 (Set.Ioo (0 : Real) tau') := by
    intro r hr
    exact (hderiv r hr).deriv
  let mid : Real := tau' / 2
  have hmid : mid ∈ Set.Ioo (0 : Real) tau' := by
    exact ⟨half_pos htau', half_lt_self htau'⟩
  have hinner : Set.EqOn mass (fun _ : Real => mass mid)
      (Set.Ioo (0 : Real) tau') := by
    intro r hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hzero hr hmid
  have hclosed : Set.EqOn mass (fun _ : Real => mass mid)
      (Set.Icc (0 : Real) tau') := by
    apply hinner.of_subset_closure hmass_cont continuousOn_const
      Set.Ioo_subset_Icc_self
    rw [closure_Ioo htau'.ne]
  refine ⟨tau', htau', htau'_tau, hu', ?_⟩
  intro s hs
  change mass s = mass 0
  exact (hclosed hs).trans (hclosed ⟨le_rfl, htau'.le⟩).symm

omit [BoundarylessManifold I M] [NeZero (Module.finrank Real E)] in
theorem heatpot_mass_on
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {tau : Real} (htau : 0 < tau) {u : Real → M → Real}
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau htau.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun r x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
      u)
    (hreg : ∀ r ∈ Set.Icc (0 : Real) tau,
      (T : Real) - r ∈ D.regular) :
    ∀ s ∈ Set.Icc (0 : Real) tau,
      (∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M)
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)) s)) =
      ∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)) 0) := by
  classical
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)
  let mass : Real → Real := fun s =>
    ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s)
  have hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tau) D.regular := by
    intro r hr
    exact hreg r hr
  have hmass_cont : ContinuousOn mass (Set.Icc (0 : Real) tau) := by
    have hgram (x₀ : M) (i j : Fin (Module.finrank Real E)) :
        ContinuousOn
          (fun p : Real × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) x₀ p.2 i j)
          (Set.Icc (0 : Real) tau ×ˢ
            (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      exact (rev_gram_smooth (I := I) (M := M) hS (T : Real) hmap x₀ i j).continuousOn
    simpa only [mass, volumeMeasureFamily, metricFamilyForMeasure] using
      (integral_family_cont (I := I) (M := M) isCompact_Icc hgram hu.jointCont)
  have hderiv (r : Real) (hr : r ∈ Set.Ioo (0 : Real) tau) :
      HasDerivAt mass 0 r := by
    have hTr : (T : Real) - r ∈ D.regular :=
      hreg r ⟨hr.1.le, hr.2.le⟩
    simpa only [mass, G] using
      heatpot_mass_deriv (I := I) (M := M) S hS T htau.le hu hr hTr
  have hdiff : DifferentiableOn Real mass (Set.Ioo (0 : Real) tau) := by
    intro r hr
    exact (hderiv r hr).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv mass) 0 (Set.Ioo (0 : Real) tau) := by
    intro r hr
    exact (hderiv r hr).deriv
  let mid : Real := tau / 2
  have hmid : mid ∈ Set.Ioo (0 : Real) tau := by
    exact ⟨half_pos htau, half_lt_self htau⟩
  have hinner : Set.EqOn mass (fun _ : Real => mass mid)
      (Set.Ioo (0 : Real) tau) := by
    intro r hr
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff hzero hr hmid
  have hclosed : Set.EqOn mass (fun _ : Real => mass mid)
      (Set.Icc (0 : Real) tau) := by
    apply hinner.of_subset_closure hmass_cont continuousOn_const
      Set.Ioo_subset_Icc_self
    rw [closure_Ioo htau.ne]
  intro s hs
  change mass s = mass 0
  exact (hclosed hs).trans (hclosed ⟨le_rfl, htau.le⟩).symm

theorem galerkinLimExt_coeff
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) {t : Real} (ht : t ∈ Icc (0 : Real) tau)
    (i : TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0) :
    (galerkinLimExt hτ hlim m t).coeff i = ulim t i := by
  rw [galerkinLimExt_mem hτ hlim m ht]
  rfl

theorem galerkinLimExt_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (m : Nat) :
    galerkinLimExt hτ hlim m 0 =
      ccTensorToHs (I := I) (M := M)
        (S.family.metric (T : Real)) 0 (m : Real) u0 := by
  apply TensorHs.ext
  funext i
  rw [galerkinLimExt_coeff hτ hlim m ⟨le_rfl, hτ⟩,
    ccTensorToHs_coeff, hlim.lim_initial i]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private theorem covGrad0_apply
    (g : SmoothRiemannianMetric I M) (U : SmoothCcTensor g 0 0)
    (x : M) (X : TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
            (I := I) (M := M) g 0 0 U).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 => X) =
      mvfderiv (I := I)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection) x X := by
  let f := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  let hf := TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) U.toSection
  let A : Tensor0SField ∞ 0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) :=
    Tensor0SField.fromScalarField ∞ f hf
  have hunit (y : M) :
      tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) y
        (unitZeroSec (I := I) (M := M) y) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply, unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hsection :
      (fun y : M =>
        (show Tensor0SSpace 0 I y →L[Real] Tensor0SSpace 0 I y from
          U.toSection y) (unitZeroSec (I := I) (M := M) y)) =
        fun y : M => A y := by
    funext y
    have hlift := TensorRSField.lift_scalar0
      (n := (∞ : WithTop ℕ∞)) U.toSection
    change U.toSection y (unitZeroSec (I := I) (M := M) y) = A y
    rw [← hlift, Tensor0SField.toRS0_apply, hunit, one_smul]
  have hscalar : Tensor0SNabla.scalarFn I M (fun y : M => A y) = f := by
    funext y
    rw [Tensor0SNabla.scalarFn_eq_apply_zero]
    change Tensor0SField.toScalarField ∞ A y = f y
    exact congrFun (Tensor0SField.toScalarField_fromScalarField ∞ f hf) y
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad_toSection_apply_natural
    (I := I) (M := M) g 0 0 U x
    (unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorCovDerivAt_def,
    tensorRSCovariantDerivative_zeroS_unit_eval, hsection,
    Tensor0SNabla.tensor0SCovariantDerivative_apply_zero, hscalar]
  change Tensor0SNabla.tensor0Iso I M x
      ((Tensor0SNabla.tensor0Iso I M x).symm
        (mvfderiv (I := I) f x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem galerkinLim_jet_mass
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ ⦃a b : Real⦄, 0 < a → a ≤ b → b < tau' →
        (∀ i, ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b)) ∧
        ∀ (j m : Nat),
          ∃ B : TensorEigenIdx (I := I) (M := M)
              (S.family.metric (T : Real)) 0 0 → Real,
            Summable B ∧
            ∀ i, ∀ t ∈ Icc a b,
              tensorSobolevWeight (I := I) (M := M) i (m : Real) *
                (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
  classical
  obtain ⟨tau', htau', htau'_tau, hsmooth⟩ :=
    galerkinLimExt_smooth (I := I) (M := M) hS hτ hlim
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro a b ha hab hb
  have hKsub : Icc a b ⊆ Ioo (0 : Real) tau' := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcoeff_smooth (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b) := by
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := S.family.metric (T : Real)) (r := 0) (s := 0)
      (a := ((0 : Nat) : Real)) i
    have hcomp : ContDiffOn Real ∞
        (fun t => L (galerkinLimExt hτ.le hlim 0 t))
        (Ioo (0 : Real) tau') := by
      with_unfolding_all
        exact L.contDiff.comp_contDiffOn (hsmooth 0)
    have hcoeff_open : ContDiffOn Real ∞
        (fun t => ulim t i) (Ioo (0 : Real) tau') := by
      refine hcomp.congr ?_
      intro t ht
      simpa only [L, q, tensorHsCoeffL_apply] using
        (galerkinLimExt_coeff hτ.le hlim 0
          ⟨ht.1.le, ht.2.le.trans htau'_tau⟩ i).symm
    exact hcoeff_open.mono hKsub
  refine ⟨hcoeff_smooth, ?_⟩
  intro j m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]
    nlinarith
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) hmp
  let U : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (galerkinLimExt hτ.le hlim (m + k) t)
  have hU : ContDiffOn Real ∞ U (Ioo (0 : Real) tau') := by
    with_unfolding_all
      exact J.contDiff.comp_contDiffOn (hsmooth (m + k))
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => iteratedDeriv j U t
  have hWopen : ContinuousOn W (Ioo (0 : Real) tau') := by
    have hF : ContinuousOn (iteratedFDeriv Real j U)
        (Ioo (0 : Real) tau') :=
      ContinuousOn.continuousOn_iteratedFDeriv hU isOpen_Ioo
        (by exact_mod_cast le_top)
    have hE :=
      (ContinuousMultilinearMap.piFieldEquiv Real (Fin j)
        (TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p))).symm.continuous
        |>.comp_continuousOn hF
    simpa only [W, iteratedDeriv_eq_equiv_comp, Function.comp_apply] using hE
  have hW : ContinuousOn W (Icc a b) := hWopen.mono hKsub
  let jet : TensorEigenIdx (I := I) (M := M) q 0 0 → Real → Real :=
    fun i t => iteratedDeriv j (fun s => ulim s i) t
  have hjet (i : TensorEigenIdx (I := I) (M := M) q 0 0)
      (t : Real) (ht : t ∈ Icc a b) :
      (W t).coeff i = jet i t := by
    have htO : t ∈ Ioo (0 : Real) tau' := hKsub ht
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (a := (m : Real) + p) i
    have hEq : Set.EqOn (fun z => L (U z)) (fun z => ulim z i)
        (Ioo (0 : Real) tau') := by
      intro z hz
      simpa only [L, U, J, q, tensorHsCoeffL_apply,
        tensorHsInclusion_coeff_apply] using
        galerkinLimExt_coeff hτ.le hlim (m + k)
          ⟨hz.1.le, hz.2.le.trans htau'_tau⟩ i
    have hUt : ContDiffWithinAt Real j U (Ioo (0 : Real) tau') t :=
      (hU t htO).of_le (by exact_mod_cast le_top)
    have hcomm := DifferentialGeometry.Analysis.iteratedDerivWithin_clm_comp
      L hUt (uniqueDiffOn_Ioo (0 : Real) tau') htO
    calc
      (W t).coeff i = L (iteratedDeriv j U t) := by
        simp only [W, L, tensorHsCoeffL_apply]
      _ = L (iteratedDerivWithin j U (Ioo (0 : Real) tau') t) :=
        congrArg L
          (iteratedDerivWithin_of_isOpen (f := U) isOpen_Ioo htO).symm
      _ = iteratedDerivWithin j (fun z => L (U z))
          (Ioo (0 : Real) tau') t := hcomm.symm
      _ = iteratedDerivWithin j (fun z => ulim z i)
          (Ioo (0 : Real) tau') t :=
        iteratedDerivWithin_congr hEq htO
      _ = iteratedDeriv j (fun z => ulim z i) t :=
        iteratedDerivWithin_of_isOpen isOpen_Ioo htO
      _ = jet i t := rfl
  have hneg : Summable (fun i : TensorEigenIdx (I := I) (M := M) q 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i
        (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left,
      neg_inj] using hpsum
  obtain ⟨B, hB, hB_le⟩ :=
    mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc W hW jet
      (fun t ht i => hjet i t ht)
  refine ⟨B, hB, ?_⟩
  intro i t ht
  simpa only [jet] using hB_le i t ht

theorem galerkinLim_mass0
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∀ m : Nat,
      ∃ B : TensorEigenIdx (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 → Real,
        Summable B ∧
        ∀ i, ∀ t ∈ Icc (0 : Real) tau,
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (ulim t i) ^ 2 ≤ B i := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  intro m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]
    nlinarith
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) hmp
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (galerkinLimExt hτ.le hlim (m + k) t)
  have hW : Continuous W := by
    with_unfolding_all
      exact J.continuous.comp (galerkinLimExt_cont hτ.le hlim (m + k))
  have hcoeff : ∀ t ∈ Icc (0 : Real) tau, ∀ i,
      (W t).coeff i = ulim t i := by
    intro t ht i
    simpa only [W, J, q, tensorHsInclusion_coeff_apply] using
      galerkinLimExt_coeff hτ.le hlim (m + k) ht i
  have hneg : Summable
      (fun i : TensorEigenIdx (I := I) (M := M) q 0 0 =>
        tensorSobolevWeight (I := I) (M := M) i
          (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left,
      neg_inj] using hpsum
  exact mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc
    W hW.continuousOn (fun i t => ulim t i) hcoeff

theorem galerkinLim_slice_cc
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    {t : Real} (ht : t ∈ Icc (0 : Real) tau) :
    ∃ U : SmoothCcTensor (S.family.metric (T : Real)) 0 0,
      (∀ m : Nat,
        ccTensorToHs (I := I) (M := M)
            (S.family.metric (T : Real)) 0 (m : Real) U =
          galerkinLimExt hτ hlim m t) ∧
      scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i s => ulim s i) t =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M)
    (S.family.metric (T : Real)) 0 0
  have h0 : 0 ≤ ((0 : Nat) : Real) := by positivity
  let u : TensorL2 0 0 (S.family.metric (T : Real)) :=
    tensorHsToL2 (I := I) (M := M)
      (g := S.family.metric (T : Real)) (r := 0) (s := 0)
      hc h0 (galerkinLimExt hτ hlim 0 t)
  have htail : EigenvalueTailSummable (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 :=
    scalar_eigen_tail (I := I) (M := M) (S.family.metric (T : Real))
  have hmem : ∀ σ : Real, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 σ,
        tensorHsToL2 (I := I) (M := M)
            (g := S.family.metric (T : Real)) (r := 0) (s := 0)
            hc hσ v = u := by
    intro σ hσ
    obtain ⟨m, hm⟩ := exists_nat_ge σ
    let J := tensorHsInclusion (I := I) (M := M)
      (g := S.family.metric (T : Real)) (r := 0) (s := 0) hm
    refine ⟨J (galerkinLimExt hτ hlim m t), ?_⟩
    let b :=
      Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) hc
    apply b.repr.injective
    ext i
    change tensorL2Coeff (I := I) (M := M) hc
        (tensorHsToL2 (I := I) (M := M)
          (g := S.family.metric (T : Real)) (r := 0) (s := 0)
            hc hσ (J (galerkinLimExt hτ hlim m t))) i =
      tensorL2Coeff (I := I) (M := M) hc u i
    rw [tensorHsToL2_tensorL2Coeff, tensorHsInclusion_coeff_apply,
      galerkinLimExt_coeff hτ hlim m ht,
      show tensorL2Coeff (I := I) (M := M) hc u i = ulim t i by
        dsimp only [u]
        rw [tensorHsToL2_tensorL2Coeff]
        exact galerkinLimExt_coeff hτ hlim 0 ht i]
  have hgate : SpectralSmoothRealizesAsSmooth (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 :=
    spectralSmoothRealizesAsSmooth_of_eigenvalueTailSummable
      (I := I) (M := M) (S.family.metric (T : Real)) 0 0 htail
  obtain ⟨U, hU⟩ := hgate u hmem
  have hrealize (m : Nat) :
      ccTensorToHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 (m : Real) U =
        galerkinLimExt hτ hlim m t := by
    apply TensorHs.ext
    funext i
    rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply, hU]
    dsimp only [u]
    rw [tensorHsToL2_tensorL2Coeff]
    calc
      (galerkinLimExt hτ hlim 0 t).coeff i = ulim t i :=
        galerkinLimExt_coeff hτ hlim 0 ht i
      _ = (galerkinLimExt hτ hlim m t).coeff i :=
        (galerkinLimExt_coeff hτ hlim m ht i).symm
  refine ⟨U, ?_, ?_⟩
  · intro m
    exact hrealize m
  · calc
      scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i s => ulim s i) t =
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 U) i) 0 := by
            funext x
            unfold scalarSpecSum
            apply tsum_congr
            intro i
            have hcoeff : tensorL2Coeff (I := I) (M := M) hc
                (SmoothCcTensor.toL2 U) i = ulim t i := by
              rw [SmoothCcTensor.toL2_apply, hU]
              dsimp only [u]
              rw [tensorHsToL2_tensorL2Coeff]
              exact galerkinLimExt_coeff hτ hlim 0 ht i
            simp only [hcoeff]
      _ = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection := by
        simpa only [hc] using scalarSpec_cc (I := I) (M := M)
          (S.family.metric (T : Real)) U

theorem galerkinLim_initial
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
        (fun i t => ulim t i) 0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection := by
  calc
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
        (fun i t => ulim t i) 0 =
      scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
        (fun i _ => tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0)
          (SmoothCcTensor.toL2 u0) i) 0 := by
      funext x
      unfold scalarSpecSum
      apply tsum_congr
      intro i
      change ulim 0 i * _ =
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0)
          (SmoothCcTensor.toL2 u0) i * _
      rw [hlim.lim_initial i]
    _ = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection :=
      scalarSpec_cc (I := I) (M := M) (S.family.metric (T : Real)) u0

theorem galerkinLim_d_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (x : M) (X : TangentSpace I x) :
    Tendsto
      (fun t => mvfderiv (I := I)
        (scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i s => ulim s i) t) x X)
      (𝓝[Set.Icc (0 : Real) tau] 0)
      (𝓝 (mvfderiv (I := I)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X)) := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) q (fun i s => ulim s i) t
  let f0 : Real := mvfderiv (I := I)
    (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X
  let D0 : Nat := Module.finrank Real E / 2 + 2
  let N : Real → Real := fun t =>
    ‖galerkinLimExt hτ hlim D0 t - galerkinLimExt hτ hlim D0 0‖
  obtain ⟨C, hC, hgrad⟩ :=
    hs_grad_low2 (I := I) (M := M) q 0
  have hN : Tendsto N (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    have hc : Continuous (fun t =>
        ‖galerkinLimExt hτ hlim D0 t - galerkinLimExt hτ hlim D0 0‖) :=
      (galerkinLimExt_cont hτ hlim D0).sub continuous_const |>.norm
    rw [nhdsWithin]
    simpa only [N, sub_self, norm_zero] using
      (hc.tendsto 0).mono_left inf_le_left
  have hupper : Tendsto
      (fun t => q.inner x X X * (C * N t) ^ 2)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    have hCN : Tendsto (fun t => C * N t)
        (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
      simpa only [mul_zero] using hN.const_mul C
    have hQN : Tendsto (fun t => q.inner x X X * (C * N t) ^ 2)
        (𝓝[Set.Icc (0 : Real) tau] 0)
        (𝓝 (q.inner x X X * (0 : Real) ^ 2)) :=
      (hCN.pow 2).const_mul (q.inner x X X)
    convert hQN using 1
    norm_num
  have hsq : Tendsto (fun t => (mvfderiv (I := I) (f t) x X - f0) ^ 2)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hupper
    filter_upwards [(@self_mem_nhdsWithin Real inferInstance 0
      (Set.Icc (0 : Real) tau))] with t ht
    obtain ⟨U, hUall, hUscalar⟩ :=
      galerkinLim_slice_cc (I := I) (M := M) hτ hlim ht
    let DU : SmoothCcTensor q 0 0 := U - u0
    have hscalar : mvfderiv (I := I) (f t) x X - f0 =
        mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection) x X := by
      have hUsmooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) U.toSection
      have h0smooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
      rw [show f t = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection by
        simpa only [f, q] using hUscalar]
      rw [show f0 = mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X by rfl]
      rw [← mvfderiv_sub_at (I := I) X
        (hUsmooth.mdifferentiable (by simp)).mdifferentiableAt
        (h0smooth.mdifferentiable (by simp)).mdifferentiableAt]
      apply congrArg (fun h : M → Real => mvfderiv (I := I) h x X)
      funext y
      simp only [DU, SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub,
        Pi.sub_apply]
    have hpoint := sq_unit_eval_le (I := I) (M := M) q x
      ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
        (I := I) (M := M) q 0 0 DU).toSection x) X
    rw [covGrad0_apply (I := I) (M := M) q DU x X] at hpoint
    have hDU : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU =
        galerkinLimExt hτ hlim D0 t - galerkinLimExt hτ hlim D0 0 := by
      have hU3 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) U =
          galerkinLimExt hτ hlim D0 t := by
        simpa only [q] using hUall D0
      have h03 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) u0 =
          galerkinLimExt hτ hlim D0 0 := by
        simpa only [q] using (galerkinLimExt_zero hτ hlim D0).symm
      dsimp only [DU]
      rw [← ccToHsLin_apply, map_sub, ccToHsLin_apply, ccToHsLin_apply,
        hU3, h03]
    rw [hscalar]
    calc
      (mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection) x X) ^ 2
          ≤ q.inner x X X *
              riemannianFiberNormSq (I := I) (M := M) q 0 1 x
                ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
                  (I := I) (M := M) q 0 0 DU).toSection x) := hpoint
      _ ≤ q.inner x X X *
          (C * ‖ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((hgrad DU).1 x)
          (DifferentialGeometry.metric_inner_self_nonneg
            (I := I) (M := M) q x X)
      _ = q.inner x X X * (C * N t) ^ 2 := by rw [hDU]
  have habs : Tendsto (fun t => |mvfderiv (I := I) (f t) x X - f0|)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    with_unfolding_all
      simpa only [Function.comp_def, ← Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hzero : Tendsto (fun t => mvfderiv (I := I) (f t) x X - f0)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa only [f, q, f0, sub_add_cancel, zero_add] using hzero.add_const f0

theorem galerkinLim_d_joint
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (a : M) (i : Fin (Module.finrank Real E)) :
    ContinuousWithinAt
      (fun p : Real × M => mvfderiv (I := I)
        (scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun k s => ulim s k) p.1) p.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i p.2))
      (Set.Icc (0 : Real) tau ×ˢ
        (trivializationAt E (TangentSpace I) a).baseSet)
      ((0 : Real), a) := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let e := trivializationAt E (TangentSpace I) a
  let Xf : (y : M) → TangentSpace I y := fun y =>
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i y
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) q (fun k s => ulim s k) t
  let f0 : M → Real :=
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection
  let base : M → Real := fun y => mvfderiv (I := I) f0 y (Xf y)
  let D0 : Nat := Module.finrank Real E / 2 + 2
  let N : Real → Real := fun t =>
    ‖galerkinLimExt hτ hlim D0 t - galerkinLimExt hτ hlim D0 0‖
  let K : Set (Real × M) := Set.Icc (0 : Real) tau ×ˢ e.baseSet
  have hae : a ∈ e.baseSet := by
    simpa only [e] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a
  have hfzero : f 0 = f0 := by
    simpa only [f, f0, q] using galerkinLim_initial (I := I) (M := M) hlim
  obtain ⟨C, hC, hgrad⟩ :=
    hs_grad_low2 (I := I) (M := M) q 0
  have hN0 : Tendsto N (𝓝 (0 : Real)) (𝓝 0) := by
    have hc : Continuous (fun t =>
        ‖galerkinLimExt hτ hlim D0 t - galerkinLimExt hτ hlim D0 0‖) :=
      (galerkinLimExt_cont hτ hlim D0).sub continuous_const |>.norm
    simpa only [N, sub_self, norm_zero] using hc.tendsto 0
  have hN : Tendsto (fun p : Real × M => N p.1)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) :=
    hN0.comp (continuousAt_fst.mono_left inf_le_left)
  have hgram0 : ContinuousWithinAt
      (fun y : M => q.inner y (Xf y) (Xf y)) e.baseSet a := by
    simpa only [q, Xf, e, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply] using
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) q a i i).continuousOn a hae
  have hmap : Set.MapsTo (fun p : Real × M => p.2) K e.baseSet := by
    intro p hp
    exact hp.2
  have hsndW : Tendsto (fun p : Real × M => p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝[e.baseSet] a) :=
    (show ContinuousWithinAt (fun p : Real × M => p.2) K ((0 : Real), a) from
      continuousWithinAt_snd).tendsto_nhdsWithin hmap
  have hgram : Tendsto
      (fun p : Real × M => q.inner p.2 (Xf p.2) (Xf p.2))
      (𝓝[K] ((0 : Real), a))
      (𝓝 (q.inner a (Xf a) (Xf a))) := by
    with_unfolding_all
      exact hgram0.tendsto.comp hsndW
  have hupper : Tendsto
      (fun p : Real × M =>
        q.inner p.2 (Xf p.2) (Xf p.2) * (C * N p.1) ^ 2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    have hCN : Tendsto (fun p : Real × M => C * N p.1)
        (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
      simpa only [mul_zero] using hN.const_mul C
    have hmul := hgram.mul (hCN.pow 2)
    convert hmul using 1
    norm_num
  have hsq : Tendsto
      (fun p : Real × M =>
        (mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2) ^ 2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun p => sq_nonneg _) ?_ hupper
    filter_upwards [(@self_mem_nhdsWithin (Real × M) inferInstance
      ((0 : Real), a) K)] with p hp
    obtain ⟨U, hUall, hUscalar⟩ :=
      galerkinLim_slice_cc (I := I) (M := M) hτ hlim hp.1
    let DU : SmoothCcTensor q 0 0 := U - u0
    have hscalar :
        mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2 =
          mvfderiv (I := I)
            (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection)
            p.2 (Xf p.2) := by
      have hUsmooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) U.toSection
      have h0smooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
      rw [show f p.1 =
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection by
        simpa only [f, q] using hUscalar]
      rw [show base p.2 = mvfderiv (I := I) f0 p.2 (Xf p.2) by rfl]
      rw [← mvfderiv_sub_at (I := I) (Xf p.2)
        (hUsmooth.mdifferentiable (by simp)).mdifferentiableAt
        (h0smooth.mdifferentiable (by simp)).mdifferentiableAt]
      apply congrArg (fun h : M → Real =>
        mvfderiv (I := I) h p.2 (Xf p.2))
      funext y
      simp only [DU, SmoothCcTensor.toSection_sub,
        TensorRSField.scalar0_sub, Pi.sub_apply]
    have hpoint := sq_unit_eval_le (I := I) (M := M) q p.2
      ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
        (I := I) (M := M) q 0 0 DU).toSection p.2) (Xf p.2)
    rw [covGrad0_apply (I := I) (M := M) q DU p.2 (Xf p.2)] at hpoint
    have hDU : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU =
        galerkinLimExt hτ hlim D0 p.1 - galerkinLimExt hτ hlim D0 0 := by
      have hU3 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) U =
          galerkinLimExt hτ hlim D0 p.1 := by
        simpa only [q] using hUall D0
      have h03 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) u0 =
          galerkinLimExt hτ hlim D0 0 := by
        simpa only [q] using (galerkinLimExt_zero hτ hlim D0).symm
      dsimp only [DU]
      rw [← ccToHsLin_apply, map_sub, ccToHsLin_apply, ccToHsLin_apply,
        hU3, h03]
    rw [hscalar]
    calc
      (mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection)
          p.2 (Xf p.2)) ^ 2
          ≤ q.inner p.2 (Xf p.2) (Xf p.2) *
              riemannianFiberNormSq (I := I) (M := M) q 0 1 p.2
                ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
                  (I := I) (M := M) q 0 0 DU).toSection p.2) := hpoint
      _ ≤ q.inner p.2 (Xf p.2) (Xf p.2) *
          (C * ‖ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((hgrad DU).1 p.2)
          (DifferentialGeometry.metric_inner_self_nonneg
            (I := I) (M := M) q p.2 (Xf p.2))
      _ = q.inner p.2 (Xf p.2) (Xf p.2) * (C * N p.1) ^ 2 := by
        rw [hDU]
  have herr : Tendsto
      (fun p : Real × M =>
        mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    have habs : Tendsto
        (fun p : Real × M =>
          |mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2|)
        (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
      with_unfolding_all
        simpa only [Function.comp_def, ← Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hX : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
      (fun y : M => (⟨y, Xf y⟩ : TotalSpace E (TangentSpace I : M → Type _))) a := by
    have hmem : (trivializationAt E (TangentSpace I) a).baseSet ∈ 𝓝 a :=
      (trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a)
    exact (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) a i).contMDiffAt
      hmem
  have hbase0 : ContinuousAt base a := by
    exact (mvfderiv_apply_contMDiffAt_of_section (I := I)
      (TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection).contMDiffAt hX).continuousAt
  have hbase : Tendsto (fun p : Real × M => base p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝 (base a)) := by
    have hsnd : Tendsto (fun p : Real × M => p.2)
        (𝓝[K] ((0 : Real), a)) (𝓝 a) :=
      (show ContinuousAt (fun p : Real × M => p.2) ((0 : Real), a) from
        continuousAt_snd).mono_left inf_le_left
    with_unfolding_all
      exact hbase0.tendsto.comp hsnd
  have hmain : Tendsto
      (fun p : Real × M => mvfderiv (I := I) (f p.1) p.2 (Xf p.2))
      (𝓝[K] ((0 : Real), a)) (𝓝 (base a)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add hbase
  change Tendsto _ (𝓝[_] ((0 : Real), a)) (𝓝 _)
  simpa only [q, e, Xf, f, f0, base, K, hfzero] using hmain

theorem galerkinLim_grad_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau sigma : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S)
    (hτ : 0 ≤ tau)
    (hσ : 0 ≤ sigma) (hστ : sigma ≤ tau)
    (hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) sigma) D.regular)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) (a : M) :
    ContinuousWithinAt
      (fun p : Real × M =>
        let g := (reverseFamily (I := I) (M := M)
          (flowG (I := I) S) (T : Real)).metric p.1
        let u := scalarSpecSum (I := I) (M := M)
          (S.family.metric (T : Real)) (fun k s => ulim s k) p.1
        g.inner p.2 (gradientFun (I := I) g u p.2)
          (gradientFun (I := I) g u p.2))
      (Set.Icc (0 : Real) sigma ×ˢ (Set.univ : Set M))
      ((0 : Real), a) := by
  classical
  let G := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) (T : Real)
  let e := trivializationAt E (TangentSpace I) a
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun k s => ulim s k) t
  let L : Set (Real × M) := Set.Icc (0 : Real) sigma ×ˢ (Set.univ : Set M)
  let O : Set (Real × M) := (Set.univ : Set Real) ×ˢ e.baseSet
  let K : Set (Real × M) := Set.Icc (0 : Real) sigma ×ˢ e.baseSet
  let Gm : Real × M → Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E)) Real := fun p =>
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) a p.2
  let dF : Real × M → Fin (Module.finrank Real E) → Real := fun p i =>
    mvfderiv (I := I) (f p.1) p.2
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i p.2)
  let rhs : Real × M → Real := fun p =>
    ∑ i, ∑ j, (Gm p)⁻¹ i j * dF p i * dF p j
  have hae : a ∈ e.baseSet := by
    simpa only [e] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a
  have hp0 : ((0 : Real), a) ∈ K := by
    exact ⟨⟨le_rfl, hσ⟩, hae⟩
  have hGm : ContinuousWithinAt Gm K ((0 : Real), a) := by
    have hpi : ContinuousWithinAt
        (fun p => (fun i j => Gm p i j :
          Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real))
        K ((0 : Real), a) := by
      rw [continuousWithinAt_pi]
      intro i
      rw [continuousWithinAt_pi]
      intro j
      exact (rev_gram_smooth (I := I) (M := M) hS (T : Real)
        hmap a i j).continuousOn ((0 : Real), a) hp0
    exact hpi
  have hdet : (Gm ((0 : Real), a)).det ≠ 0 := by
    exact ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (G.metric 0) a hae)
  have hinvAt : ContinuousAt Inv.inv (Gm ((0 : Real), a)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hinv : ContinuousWithinAt (fun p => (Gm p)⁻¹) K ((0 : Real), a) :=
    hinvAt.comp_continuousWithinAt hGm
  have hinvEntry (i j : Fin (Module.finrank Real E)) :
      ContinuousWithinAt (fun p => (Gm p)⁻¹ i j) K ((0 : Real), a) := by
    exact (continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hinv i) j)
  have hdF (i : Fin (Module.finrank Real E)) :
      ContinuousWithinAt (fun p => dF p i) K ((0 : Real), a) := by
    have hjoint := galerkinLim_d_joint (I := I) (M := M) hτ hlim a i
    have hsub : Set.Icc (0 : Real) sigma ×ˢ
        (trivializationAt E (TangentSpace I) a).baseSet ⊆
        Set.Icc (0 : Real) tau ×ˢ
          (trivializationAt E (TangentSpace I) a).baseSet := by
      rintro ⟨t, x⟩ htx
      exact ⟨⟨htx.1.1, htx.1.2.trans hστ⟩, htx.2⟩
    simpa only [dF, f, K, e] using hjoint.mono hsub
  have hrhs : ContinuousWithinAt rhs K ((0 : Real), a) := by
    dsimp only [rhs]
    refine tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => ?_
    exact ((hinvEntry i j).mul (hdF i)).mul (hdF j)
  have hnorm (p : Real × M) (hp : p ∈ K) :
      (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) = rhs p := by
    let df : Tensor0SSpace 1 I p.2 :=
      differential1FormFun (I := I) (f p.1) p.2
    have hsharp :
        cotangentSharp (I := I) (G.metric p.1) p.2 df =
          gradientFun (I := I) (G.metric p.1) (f p.1) p.2 := by
      apply tangentFlatLinear_injective (I := I) (G.metric p.1) p.2
      ext X
      change (G.metric p.1).inner p.2
          (cotangentSharp (I := I) (G.metric p.1) p.2 df) X =
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) X
      rw [cotangentSharp_inner, cotangentToDual_apply]
      exact differential1FormFun_apply_eq_inner_gradientFun
        (I := I) (G.metric p.1) (f p.1) p.2 X
    have hInv : MetricInverseInBasis (I := I) (G.metric p.1) p.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2)
        (fun i j => (Gm p)⁻¹ i j) := by
      intro i j
      have hunit : IsUnit (Gm p).det := isUnit_iff_ne_zero.2
        (ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (G.metric p.1) a hp.2))
      have hGb (i' j' : Fin (Module.finrank Real E)) :
          (G.metric p.1).inner p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 i')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 j') = Gm p i' j' := by
        rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
        rfl
      constructor
      · have hmul : (∑ k, (Gm p)⁻¹ i k * Gm p k j) =
            ((Gm p)⁻¹ * Gm p) i j := (Matrix.mul_apply).symm
        rw [Finset.sum_congr rfl fun k _ => by rw [hGb k j], hmul,
          Matrix.nonsing_inv_mul (Gm p) hunit, Matrix.one_apply]
      · have hmul : (∑ k, Gm p i k * (Gm p)⁻¹ k j) =
            (Gm p * (Gm p)⁻¹) i j := (Matrix.mul_apply).symm
        rw [Finset.sum_congr rfl fun k _ => by rw [hGb i k], hmul,
          Matrix.mul_nonsing_inv (Gm p) hunit, Matrix.one_apply]
    calc
      (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) =
          cotangentInner (I := I) (G.metric p.1) p.2 df df := by
        rw [cotangentInner_eq_sharp, hsharp]
      _ = ∑ i, ∑ j, (Gm p)⁻¹ i j *
          cotangentToDual (I := I) df (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 i) *
          cotangentToDual (I := I) df (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 j) :=
        cotangentInner_eq_coord (I := I) (G.metric p.1) p.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2) (fun i j => (Gm p)⁻¹ i j)
          hInv df df
      _ = rhs p := by
        dsimp only [rhs]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [df, dF, cotangentToDual_apply,
          differential1FormFun_apply_eq_mvfderiv, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  have hlocal : ContinuousWithinAt
      (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2))
      K ((0 : Real), a) := by
    exact hrhs.congr (fun p hp => hnorm p hp) (hnorm ((0 : Real), a) hp0)
  have hKO : K = L ∩ O := by
    ext p
    simp only [K, L, O, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_inter_iff]
    tauto
  have hO : O ∈ 𝓝 ((0 : Real), a) := by
    exact (isOpen_univ.prod e.open_baseSet).mem_nhds ⟨Set.mem_univ _, hae⟩
  rw [hKO] at hlocal
  have hglobal := (continuousWithinAt_inter hO).mp hlocal
  simpa only [G, f, L, reverse_metric] using hglobal

theorem galerkinLim_joint_cont
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ContinuousOn
      (fun q : Real × M =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i t => ulim t i) q.1 q.2)
      (Icc (0 : Real) tau ×ˢ (Set.univ : Set M)) := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  have hc : ∀ i : TensorEigenIdx (I := I) (M := M) q 0 0,
      ContDiffOn Real (0 : Nat) (fun t => ulim t i) Set.univ := by
    intro i
    exact contDiffOn_zero.mpr (hlim.lim_cont i).continuousOn
  have hmass : ∀ j : Nat, j ≤ 0 → ∀ m : Nat,
      ∃ B : TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧
        ∀ i t, t ∈ Icc (0 : Real) tau →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
    intro j hj m
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    obtain ⟨B, hB, hB_le⟩ :=
      galerkinLim_mass0 (I := I) (M := M) hτ hlim m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    simpa only [iteratedDeriv_zero] using hB_le i t ht
  exact (scalar_path_recon (I := I) (M := M) q htail hτ 0
    (fun i t => ulim t i) isOpen_univ (Set.subset_univ _) hc hmass).continuousOn

theorem galerkinLim_joint_smooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ ⦃a b : Real⦄, 0 < a → a < b → b < tau' → ∀ N : Nat,
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) (N : Nat)
          (fun q : Real × M =>
            scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
              (fun i t => ulim t i) q.1 q.2)
          (Icc a b ×ˢ (Set.univ : Set M)) := by
  classical
  obtain ⟨tau', htau', htau'_tau, hjet⟩ :=
    galerkinLim_jet_mass (I := I) (M := M) hS hτ hlim
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro a b ha hab hb N
  let a₀ : Real := a / 2
  let b₀ : Real := (b + tau') / 2
  have ha₀ : 0 < a₀ := by
    dsimp only [a₀]
    linarith
  have hab₀ : a₀ ≤ b₀ := by
    dsimp only [a₀, b₀]
    linarith
  have hb₀ : b₀ < tau' := by
    dsimp only [b₀]
    linarith
  obtain ⟨hcoeff, hmass⟩ := hjet ha₀ hab₀ hb₀
  have hinner : Icc a b ⊆ Ioo a₀ b₀ := by
    intro t ht
    constructor <;> dsimp only [a₀, b₀] <;> linarith [ht.1, ht.2]
  refine scalar_path_recon (I := I) (M := M) q htail hab N
    (fun i t => ulim t i) isOpen_Ioo hinner ?_ ?_
  · intro i
    exact ((hcoeff i).mono Ioo_subset_Icc_self).of_le
      (by exact_mod_cast le_top)
  · intro j _hj m
    obtain ⟨B, hB, hB_le⟩ := hmass j m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    exact hB_le i t (Ioo_subset_Icc_self (hinner ht))

theorem galerkinLim_joint_top
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun q : Real × M =>
          scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
            (fun i t => ulim t i) q.1 q.2)
        (Ioo (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
  obtain ⟨tau', htau', htau'_tau, hfin⟩ :=
    galerkinLim_joint_smooth (I := I) (M := M) hS hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  rw [contMDiffOn_infty]
  intro N p hp
  let a : Real := p.1 / 2
  let b : Real := (p.1 + tau') / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [hp.1.1]
  have hab : a < b := by
    dsimp only [a, b]
    linarith [hp.1.2]
  have hb : b < tau' := by
    dsimp only [b]
    linarith [hp.1.2]
  have hat : a < p.1 := by
    dsimp only [a]
    linarith [hp.1.1]
  have htb : p.1 < b := by
    dsimp only [b]
    linarith [hp.1.2]
  have hpab : p ∈ Icc a b ×ˢ (Set.univ : Set M) :=
    ⟨⟨hat.le, htb.le⟩, Set.mem_univ _⟩
  have hnhds : Icc a b ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hat htb) univ_mem
  exact ((hfin ha hab hb N) p hpab).contMDiffAt hnhds |>.contMDiffWithinAt

theorem galerkinLim_grad_cont
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S)
    (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ContinuousOn
        (fun p : Real × M =>
          let g := (reverseFamily (I := I) (M := M)
            (flowG (I := I) S) (T : Real)).metric p.1
          let u := scalarSpecSum (I := I) (M := M)
            (S.family.metric (T : Real)) (fun k s => ulim s k) p.1
          g.inner p.2 (gradientFun (I := I) g u p.2)
            (gradientFun (I := I) g u p.2))
        (Set.Icc (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
  classical
  obtain ⟨tauTop, htauTop, htauTop_le, hjoint⟩ :=
    galerkinLim_joint_top (I := I) (M := M) hS hτ hlim
  let W : Set Real := (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hWopen : IsOpen W :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have h0W : (0 : Real) ∈ W := by
    change (T : Real) - 0 ∈ D.regular
    simpa only [sub_zero] using T.2
  obtain ⟨l, w, h0lw, hlw⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hWopen.mem_nhds h0W)
  let tauCore : Real := min tauTop (min tau (w / 2))
  have htauCore : 0 < tauCore := by
    dsimp only [tauCore]
    exact lt_min htauTop (lt_min hτ (half_pos h0lw.2))
  have htauCore_top : tauCore ≤ tauTop := by
    exact min_le_left _ _
  have htauCore_tau : tauCore ≤ tau := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmapCore : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tauCore) D.regular := by
    intro r hr
    apply hlw
    refine ⟨h0lw.1.trans_le hr.1, ?_⟩
    exact lt_of_le_of_lt
      (hr.2.trans ((min_le_right tauTop (min tau (w / 2))).trans
        (min_le_right tau (w / 2))))
      (half_lt_self h0lw.2)
  let tau' : Real := tauCore / 2
  have htau' : 0 < tau' := by
    dsimp only [tau']
    linarith
  have htau'_core : tau' < tauCore := by
    dsimp only [tau']
    linarith
  have htau'_tau : tau' ≤ tau :=
    le_trans htau'_core.le htauCore_tau
  let G := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) (T : Real)
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun k s => ulim s k) t
  have hmapOpen : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Ioo (0 : Real) tauCore) D.regular := by
    intro r hr
    exact hmapCore ⟨hr.1.le, hr.2.le⟩
  have hpos := gradSq_joint (I := I) G.metric isOpen_Ioo
    (rev_gram_smooth (I := I) (M := M) hS (T : Real) hmapOpen)
    f (by
      simpa only [f] using hjoint.mono (Set.prod_mono
        (Set.Ioo_subset_Ioo le_rfl htauCore_top) Set.Subset.rfl))
  refine ⟨tau', htau', htau'_tau, ?_⟩
  rintro ⟨t, x⟩ htx
  by_cases ht0 : t = 0
  · subst t
    have hzero := galerkinLim_grad_zero (I := I) (M := M)
      hS hτ.le htauCore.le htauCore_tau hmapCore hlim x
    refine hzero.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, le_trans hp.1.2 htau'_core.le⟩, hp.2⟩
  · have htpos : 0 < t := lt_of_le_of_ne htx.1.1 (Ne.symm ht0)
    have htcore : t < tauCore := lt_of_le_of_lt htx.1.2 htau'_core
    have hopen : (t, x) ∈ Set.Ioo (0 : Real) tauCore ×ˢ
        (Set.univ : Set M) := ⟨⟨htpos, htcore⟩, Set.mem_univ x⟩
    have hnhds : Set.Ioo (0 : Real) tauCore ×ˢ (Set.univ : Set M) ∈
        𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hopen
    exact ((hpos (t, x) hopen).contMDiffAt hnhds).continuousAt.continuousWithinAt

theorem galerkinLim_slice_pos
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ t ∈ Ioo (0 : Real) tau',
        ContMDiff I 𝓘(Real) ∞
          (scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
            (fun i s => ulim s i) t) := by
  obtain ⟨tau', htau', htau'_tau, htop⟩ :=
    galerkinLim_joint_top (I := I) (M := M) hS hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro t ht
  have harg : ContMDiffOn I (𝓘(Real, Real).prod I) ∞
      (fun x : M => (t, x)) Set.univ :=
    (contMDiffOn_const (c := t)).prodMk contMDiffOn_id
  have hmaps : Set.MapsTo (fun x : M => (t, x)) Set.univ
      (Ioo (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
    intro x _hx
    exact ⟨ht, Set.mem_univ x⟩
  exact contMDiffOn_univ.mp (htop.comp (f := fun x : M => (t, x)) harg hmaps)

theorem galerkinLim_pde
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ t ∈ Ioo (0 : Real) tau', ∀ x : M,
        HasDerivAt
          (fun s =>
            scalarSpecSum (I := I) (M := M)
              (S.family.metric (T : Real))
              (fun i r => ulim r i) s x)
          (laplacianAt (I := I) (flowG (I := I) S) ((T : Real) - t)
              (scalarSpecSum (I := I) (M := M)
                (S.family.metric (T : Real))
                (fun i r => ulim r i) t) x +
            (conjCoeff (I := I) (M := M) S ((T : Real) - t) : M → Real) x *
              scalarSpecSum (I := I) (M := M)
                (S.family.metric (T : Real))
                (fun i r => ulim r i) t x) t := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨tauJ, htauJ, htauJ_tau, hjet⟩ :=
    galerkinLim_jet_mass (I := I) (M := M) hS hτ hlim
  obtain ⟨tauD, htauD, _htauD_one, _hreg, hcore⟩ :=
    exists_uniform_lapDiffHs_apply_ccTensorToHs (I := I) (M := M) S.family.metric hS.smoothMetric T
  obtain ⟨tauV, htauV, _htauV_tau, hlift⟩ :=
    galerkinLimVelocity_lift (I := I) (M := M) hS hτ hlim
  obtain ⟨w, _hwcont, hw0, hwcan⟩ := hlift 0
  let tau' : Real := min tauJ (min tauD tauV)
  have htau' : 0 < tau' := by
    dsimp only [tau']
    exact lt_min htauJ (lt_min htauD htauV)
  have htau'_J : tau' ≤ tauJ := by
    dsimp only [tau']
    exact min_le_left _ _
  have htau'_D : tau' ≤ tauD := by
    dsimp only [tau']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htau'_V : tau' ≤ tauV := by
    dsimp only [tau']
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau', htau', htau'_J.trans htauJ_tau, ?_⟩
  intro t ht x
  have htJ : t < tauJ := ht.2.trans_le htau'_J
  have htDlt : t < tauD := ht.2.trans_le htau'_D
  have htVlt : t < tauV := ht.2.trans_le htau'_V
  have htTauOpen : t ∈ Ioo (0 : Real) tau :=
    ⟨ht.1, htJ.trans_le htauJ_tau⟩
  have htTau : t ∈ Icc (0 : Real) tau :=
    ⟨htTauOpen.1.le, htTauOpen.2.le⟩
  have htD : t ∈ Icc (0 : Real) tauD := ⟨ht.1.le, htDlt.le⟩
  have htV : t ∈ Icc (0 : Real) tauV := ⟨ht.1.le, htVlt.le⟩
  obtain ⟨U, hUall, hscalar⟩ :=
    galerkinLim_slice_cc (I := I) (M := M) hτ.le hlim htTau
  let f : M → Real :=
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f := by
    exact TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) U.toSection
  have hscalar' :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => ulim s i) t = f := by
    simpa only [q, f] using hscalar
  let h : SmoothRiemannianMetric I M := S.family.metric ((T : Real) - t)
  let zeta : C^∞⟮I, M; Real⟯ :=
    conjCoeff (I := I) (M := M) S ((T : Real) - t)
  let W : SmoothCcTensor q 0 0 :=
    rawTensorConnLapSmooth (I := I) q 0 0 U +
      scalarLapDiffCc (I := I) q h U +
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
          (I := I) (M := M) q 0 0 zeta U
  let U3 : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    ccTensorToHs (I := I) (M := M) q 0 (((1 : Nat) : Real) + 2) U
  let U1 : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) U
  let Ubar : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 + 2 : Nat) : Real) = ((1 : Nat) : Real) + 2)
      (galerkinLimExt hτ.le hlim (1 + 2) t)
  let U1bar : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 : Nat) : Real) ≤ ((1 : Nat) : Real) + 2) Ubar
  have hUbar : Ubar = U3 := by
    apply TensorHs.ext
    funext i
    simp only [Ubar, TensorHs.castEquiv_coeff]
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0
          (((1 + 2 : Nat) : Real)) => v.coeff i)
      (hUall (1 + 2))
    simpa only [U3, q, ccTensorToHs_coeff] using hi.symm
  have hU1bar : U1bar = U1 := by
    apply TensorHs.ext
    funext i
    simp only [U1bar, tensorHsInclusion_coeff_apply]
    rw [hUbar]
    simp only [U3, U1, ccTensorToHs_coeff]
  have hlapCore :
      tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (rawTensorConnLapSmooth (I := I) q 0 0 U) := by
    simpa only [U3] using
      tensorScaleLaplacian_apply_ccTensorToHs (I := I) (M := M) q ((1 : Nat) : Real) U
  have hdiffCore :
      lapDiffHs (I := I) (M := M) q h 1 U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (scalarLapDiffCc (I := I) q h U) := by
    simpa only [q, h, U3] using hcore (1 : Nat) t htD U
  have hpotCore :
      scalarPotHs (I := I) (M := M) q zeta 1 U1 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
            (I := I) (M := M) q 0 0 zeta U) := by
    simpa only [U1] using
      scalarPotHs_apply_ccTensorToHs (I := I) (M := M) q zeta 1 U
  have hvelExpand :
      galerkinLimVelocityHs hτ.le hlim 1 t =
        tensorScaleLaplacian (I := I) (M := M)
            (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) Ubar +
          lapDiffHs (I := I) (M := M) q h 1 Ubar +
          scalarPotHs (I := I) (M := M) q zeta 1 U1bar := by
    rfl
  have hW1 :
      ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W =
        galerkinLimVelocityHs hτ.le hlim 1 t := by
    calc
      _ = ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (rawTensorConnLapSmooth (I := I) q 0 0 U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (scalarLapDiffCc (I := I) q h U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                (I := I) (M := M) q 0 0 zeta U) := by
              simp only [W, ccTensorToHs_add]
      _ = tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 +
            lapDiffHs (I := I) (M := M) q h 1 U3 +
            scalarPotHs (I := I) (M := M) q zeta 1 U1 := by
              rw [← hlapCore, ← hdiffCore, ← hpotCore]
      _ = _ := by
        rw [← hUbar, ← hU1bar]
        exact hvelExpand.symm
  let J10 := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : ((0 : Nat) : Real) ≤ ((1 : Nat) : Real))
  have hcan :
      J10 (ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W) =
        galerkinLimVelocityCan hτ.le hlim 0 t := by
    have hz := congrArg J10 hW1
    simpa only [J10, galerkinLimVelocityCan, q] using hz
  let tt : Icc (0 : Real) tauV := ⟨t, htV⟩
  have hWcoeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2 W) i =
        (galerkinLimVelocity hτ.le hlim t).coeff i := by
    have h1 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) hcan
    have h2 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) (hwcan tt)
    have h3 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 (0 : Real) =>
        z.coeff i) (hw0 tt)
    calc
      _ = (ccTensorToHs (I := I) (M := M) q 0
          ((1 : Nat) : Real) W).coeff i := by
        simpa only [hc] using
          (ccTensorToHs_coeff (I := I) (M := M) q 0
            ((1 : Nat) : Real) W i).symm
      _ = (galerkinLimVelocityCan hτ.le hlim 0 t).coeff i := by
        simpa only [J10, tensorHsInclusion_coeff_apply] using h1
      _ = (w tt).coeff i := by
        simpa only [tt] using h2.symm
      _ = (galerkinLimVelocity hτ.le hlim t).coeff i := by
        simpa only [tt, tensorHsInclusion_coeff_apply] using h3
  let a : Real := t / 2
  let b : Real := (t + tauJ) / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [ht.1]
  have hab : a < b := by
    dsimp only [a, b]
    linarith [htJ]
  have hb : b < tauJ := by
    dsimp only [b]
    linarith [htJ]
  obtain ⟨_hcoeff, hmass⟩ := hjet ha hab.le hb
  have hIcc : Icc a b ⊆ Ioo (0 : Real) tau := by
    intro s hs
    constructor
    · exact ha.trans_le hs.1
    · exact hs.2.trans_lt (hb.trans_le htauJ_tau)
  have htIcc : t ∈ Icc a b := by
    constructor <;> dsimp only [a, b] <;> linarith [ht.1, htJ]
  have hat : a < t := by
    dsimp only [a]
    linarith [ht.1]
  have htb : t < b := by
    dsimp only [b]
    linarith [htJ]
  have hmass1 : ∀ j : Nat, j ≤ 1 → ∀ m : Nat,
      ∃ B : TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧
        ∀ i s, s ∈ Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun r => ulim r i) s) ^ 2 ≤ B i := by
    intro j _hj m
    simpa only [q] using hmass j m
  have hderiv :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x) t := by
    exact (scalarSpec_d1 (I := I) (M := M) q htail hab
      (fun i r => ulim r i) isOpen_Ioo hIcc
      (fun i => galerkinLim_mode_c1 hτ hlim i) hmass1 x htIcc).hasDerivAt
        (Icc_mem_nhds hat htb)
  have hderivSeries :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x =
        scalarSpecSum (I := I) (M := M) q
          (fun i _ => (galerkinLimVelocity hτ.le hlim t).coeff i) t x := by
    unfold scalarSpecSum
    apply tsum_congr
    intro i
    change deriv (fun r => ulim r i) t * _ =
      (galerkinLimVelocity hτ.le hlim t).coeff i * _
    rw [(galerkinLim_mode_deriv hτ hlim htTauOpen i).deriv]
  have hseriesW :
      scalarSpecSum (I := I) (M := M) q
          (fun i _ => (galerkinLimVelocity hτ.le hlim t).coeff i) t x =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x := by
    calc
      _ = scalarSpecSum (I := I) (M := M) q
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 W) i) 0 x := by
              unfold scalarSpecSum
              apply tsum_congr
              intro i
              change (galerkinLimVelocity hτ.le hlim t).coeff i * _ =
                tensorL2Coeff (I := I) (M := M) hc
                  (SmoothCcTensor.toL2 W) i * _
              rw [hWcoeff i]
      _ = _ := congrFun (scalarSpec_cc (I := I) (M := M) q W) x
  have htime :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x) t :=
    hderiv.congr_deriv (hderivSeries.trans hseriesW)
  have hWscalar :
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x =
        ΔG (I := I) h ⟨_, hf⟩ x + (zeta : M → Real) x * f x := by
    simp only [W, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
      Pi.add_apply, rawLap_cc_scalar (I := I) (M := M) q U x,
      scalarLapDiff_eq (I := I) (M := M) q h U x,
      DifferentialGeometry.Analysis.Sobolev.scalar0_smul_cc
        (I := I) (M := M) q zeta U x, f]
    ring
  have hlap :
      laplacianAt (I := I) (flowG (I := I) S) ((T : Real) - t) f x =
        ΔG (I := I) h ⟨_, hf⟩ x := by
    with_unfolding_all
      simpa only [h, flowG, SolutionOn.family] using
        (laplacianAt_eq_delta (I := I) (M := M)
          (flowG (I := I) S) ((T : Real) - t) hf (by rfl) x)
  refine htime.congr_deriv ?_
  rw [hscalar']
  rw [hlap]
  simpa only [zeta] using hWscalar

theorem heatpot_of_gallim
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ tau ∧
      DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
        (RealTimeInterval.closed 0 tau' htau'.le)
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
        (fun s x =>
          (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
        (fun s x =>
          scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
            (fun i r => ulim r i) s x) := by
  obtain ⟨tauP, htauP, htauP_tau, hpde⟩ :=
    galerkinLim_pde (I := I) (M := M) hS hτ hlim
  obtain ⟨tauS, htauS, _htauS_tau, hsmooth⟩ :=
    galerkinLim_joint_top (I := I) (M := M) hS hτ hlim
  obtain ⟨tauL, htauL, _htauL_tau, hslice⟩ :=
    galerkinLim_slice_pos (I := I) (M := M) hS hτ hlim
  have hcont := galerkinLim_joint_cont (I := I) (M := M) hτ hlim
  let rho : Real := min tauP (min tauS tauL)
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min htauP (lt_min htauS htauL)
  have hrhoP : rho ≤ tauP := by
    dsimp only [rho]
    exact min_le_left _ _
  have hrhoS : rho ≤ tauS := by
    dsimp only [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrhoL : rho ≤ tauL := by
    dsimp only [rho]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let tau' : Real := rho / 2
  have htau' : 0 < tau' := by
    dsimp only [tau']
    positivity
  have htau'P : tau' < tauP := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoP
  have htau'S : tau' < tauS := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoS
  have htau'L : tau' < tauL := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoL
  have htau'_tau : tau' ≤ tau :=
    (htau'P.trans_le htauP_tau).le
  refine ⟨tau', htau', htau'_tau, ?_⟩
  refine
    { jointSmooth := ?_
      jointCont := ?_
      sliceSmooth := ?_
      equation := ?_ }
  · exact hsmooth.mono (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact ⟨⟨hs.1, hs.2.trans htau'S⟩, hx⟩)
  · exact hcont.mono (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact ⟨⟨hs.1, hs.2.trans htau'_tau⟩, hx⟩)
  · intro s hs
    change s ∈ Icc (0 : Real) tau' at hs
    by_cases hs0 : s = 0
    · subst s
      rw [galerkinLim_initial (I := I) (M := M) hlim]
      exact TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      exact hslice s ⟨hspos, hs.2.trans_lt htau'L⟩
  · intro s hs x
    change s ∈ Ioo (0 : Real) tau' at hs
    have hsP : s ∈ Ioo (0 : Real) tauP :=
      ⟨hs.1, hs.2.trans htau'P⟩
    with_unfolding_all
      simpa only [laplacianAt, reverseFamily, flowG, SolutionOn.family] using hpde s hsP x

omit [SigmaCompactSpace M] in
theorem exists_heat_potential
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    (u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ 1 ∧
      ∃ u : Real → M → Real,
        DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
          (RealTimeInterval.closed 0 tau' htau'.le)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
          (fun s x =>
            (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
          u ∧
        u 0 = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection := by
  obtain ⟨tau, htau, htau_one, hsubseq⟩ :=
    scalar_galerkin_subseq (I := I) (M := M) S hS T
  obtain ⟨V, phi, ulim, hlim⟩ := hsubseq u0
  obtain ⟨tau', htau', htau'_tau, hpot⟩ :=
    heatpot_of_gallim (I := I) (M := M) hS htau hlim
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun i r => ulim r i) s x
  refine ⟨tau', htau', htau'_tau.trans htau_one, u, ?_, ?_⟩
  · simpa only [u] using hpot
  · simpa only [u] using galerkinLim_initial (I := I) (M := M) hlim

omit [SigmaCompactSpace M] in
theorem exists_conjugate_heat_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    (u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ 1 ∧
      ∃ u : Real → M → Real,
        IsConjHeatOn
          (RealTimeInterval.closed 0 tau' htau'.le)
          (flowG (I := I) S) S.scalar u (T : Real) ∧
        u (T : Real) =
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection := by
  obtain ⟨tau', htau', htau'_one, v, hv, hv0⟩ :=
    exists_heat_potential (I := I) (M := M) S hS T u0
  have hv' :
      DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
        (RealTimeInterval.closed 0 tau' htau'.le)
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
        (fun s x => -S.scalar ((T : Real) - s) x) v := by
    simpa only [conjCoeff_apply] using hv
  let u : Real → M → Real := reverseHeat (T : Real) v
  refine ⟨tau', htau', htau'_one, u, ?_, ?_⟩
  · simpa only [u] using
      conj_heat_of_pot (I := I) (M := M)
        (RealTimeInterval.closed 0 tau' htau'.le)
        (flowG (I := I) S) S.scalar v (T : Real) hv'
  · change v ((T : Real) - (T : Real)) =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection
    simpa only [sub_self] using hv0

omit [SigmaCompactSpace M] in
theorem gallim_nonneg
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    (u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0)
    (hinit : ∀ x : M,
      0 ≤ TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection x) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ 1 ∧
      ∃ u : Real → M → Real,
        DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
          (RealTimeInterval.closed 0 tau' htau'.le)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
          (fun s x =>
            (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
          u ∧
        u 0 = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection ∧
        ∀ s ∈ Set.Icc (0 : Real) tau', ∀ x : M, 0 ≤ u s x := by
  obtain ⟨tauH, htauH, htauH_one, u, hu, hu0⟩ :=
    exists_heat_potential (I := I) (M := M) S hS T u0
  obtain ⟨tauC, htauC, _htauC_one, C, _hCnonneg, hC⟩ :=
    conjCoeff_bound (I := I) (M := M) S hS T
  let tau' : Real := min tauH tauC
  have htau' : 0 < tau' := by
    simpa only [tau'] using lt_min htauH htauC
  have htau'_H : tau' ≤ tauH := min_le_left _ _
  have htau'_C : tau' ≤ tauC := min_le_right _ _
  have htau'_one : tau' ≤ 1 := htau'_H.trans htauH_one
  have hcarrier :
      (RealTimeInterval.closed 0 tau' htau'.le).carrier ⊆
        (RealTimeInterval.closed 0 tauH htauH.le).carrier := by
    change Set.Icc (0 : Real) tau' ⊆ Set.Icc (0 : Real) tauH
    exact Set.Icc_subset_Icc le_rfl htau'_H
  have hregular :
      (RealTimeInterval.closed 0 tau' htau'.le).regular ⊆
        (RealTimeInterval.closed 0 tauH htauH.le).regular := by
    change Set.Ioo (0 : Real) tau' ⊆ Set.Ioo (0 : Real) tauH
    intro s hs
    exact ⟨hs.1, hs.2.trans_le htau'_H⟩
  have hu' := hu.mono hcarrier hregular
  have hV : ∀ s : Real, s ∈ Set.Icc (0 : Real) tau' → ∀ x : M,
      (conjCoeff (I := I) (M := M) S
        ((T : Real) - s) : M → Real) x ≤ C := by
    intro s hs x
    exact (le_abs_self _).trans
      (hC s ⟨hs.1, hs.2.trans htau'_C⟩ x)
  have huinit : ∀ x : M, 0 ≤ u 0 x := by
    intro x
    rw [hu0]
    exact hinit x
  have hnonneg :=
    DifferentialGeometry.Analysis.Parabolic.heat_pot_nonneg
      (I := I) (M := M)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      htau'.le
      (fun s x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
      u hu' C hV huinit
  exact ⟨tau', htau', htau'_one, u, hu', hu0, hnonneg⟩

omit [SigmaCompactSpace M] in
theorem gallim_pos
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    (u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0)
    (hinit : ∀ x : M,
      0 < TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection x) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ 1 ∧
      ∃ u : Real → M → Real,
        DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
          (RealTimeInterval.closed 0 tau' htau'.le)
          (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
          (fun s x =>
            (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
          u ∧
        u 0 = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection ∧
        ∀ s ∈ Set.Icc (0 : Real) tau', ∀ x : M, 0 < u s x := by
  obtain ⟨tauH, htauH, htauH_one, u, hu, hu0⟩ :=
    exists_heat_potential (I := I) (M := M) S hS T u0
  obtain ⟨tauC, htauC, _htauC_one, C, _hCnonneg, hC⟩ :=
    conjCoeff_bound (I := I) (M := M) S hS T
  let tau' : Real := min tauH tauC
  have htau' : 0 < tau' := by
    simpa only [tau'] using lt_min htauH htauC
  have htau'_H : tau' ≤ tauH := min_le_left _ _
  have htau'_C : tau' ≤ tauC := min_le_right _ _
  have htau'_one : tau' ≤ 1 := htau'_H.trans htauH_one
  have hcarrier :
      (RealTimeInterval.closed 0 tau' htau'.le).carrier ⊆
        (RealTimeInterval.closed 0 tauH htauH.le).carrier := by
    change Set.Icc (0 : Real) tau' ⊆ Set.Icc (0 : Real) tauH
    exact Set.Icc_subset_Icc le_rfl htau'_H
  have hregular :
      (RealTimeInterval.closed 0 tau' htau'.le).regular ⊆
        (RealTimeInterval.closed 0 tauH htauH.le).regular := by
    change Set.Ioo (0 : Real) tau' ⊆ Set.Ioo (0 : Real) tauH
    intro s hs
    exact ⟨hs.1, hs.2.trans_le htau'_H⟩
  have hu' := hu.mono hcarrier hregular
  have hV : ∀ s : Real, s ∈ Set.Icc (0 : Real) tau' → ∀ x : M,
      |(conjCoeff (I := I) (M := M) S
        ((T : Real) - s) : M → Real) x| ≤ C := by
    intro s hs x
    exact hC s ⟨hs.1, hs.2.trans htau'_C⟩ x
  have huinit : ∀ x : M, 0 < u 0 x := by
    intro x
    rw [hu0]
    exact hinit x
  have hpos :=
    DifferentialGeometry.Analysis.Parabolic.heat_pot_pos
      (I := I) (M := M)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      htau'.le
      (fun s x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
      u hu' C hV huinit
  exact ⟨tau', htau', htau'_one, u, hu', hu0, hpos⟩

theorem gallim_unit_pos
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime) :
    IsEmpty M ∨
      ∃ tau : Real, ∃ htau : 0 < tau, tau ≤ 1 ∧
        ∃ u : Real → M → Real,
          DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
            (RealTimeInterval.closed 0 tau htau.le)
            (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
            (fun s x =>
              (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
            u ∧
          (∀ s ∈ Set.Icc (0 : Real) tau, ∀ x : M, 0 < u s x) ∧
          ∀ s ∈ Set.Icc (0 : Real) tau,
            (∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M)
              (reverseFamily (I := I) (M := M)
                (flowG (I := I) S) (T : Real)) s)) = 1 := by
  rcases unit_initial_or_empty (I := I) (M := M)
      (S.family.metric (T : Real)) with hM | ⟨u0, hinit, hunit⟩
  · exact Or.inl hM
  · right
    obtain ⟨tau, htau, htau_one, u, hu, hu0, hpos⟩ :=
      gallim_pos (I := I) (M := M) S hS T u0 hinit
    obtain ⟨tau', htau', htau'_tau, hu', hmass⟩ :=
      heatpot_mass_eq (I := I) (M := M) S hS T htau hu
    refine ⟨tau', htau', htau'_tau.trans htau_one, u, hu', ?_, ?_⟩
    · intro s hs x
      exact hpos s ⟨hs.1, hs.2.trans htau'_tau⟩ x
    · have hmass0 :
          (∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
            (reverseFamily (I := I) (M := M)
              (flowG (I := I) S) (T : Real)) 0)) = 1 := by
        rw [hu0]
        with_unfolding_all
          simpa only [volumeMeasureFamily, metricFamilyForMeasure,
            riemannianMeasureFamily, reverseFamily, flowG, SolutionOn.family, sub_zero] using hunit
      intro s hs
      exact (hmass s hs).trans hmass0

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Classical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Span.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [BoundarylessManifold I M] in
theorem conjA1_on
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {h : Real}
    (hreg : ∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) :
    ∃ C1 : NNReal,
      ContinuousOn (fun s : Real ↦ conjA1 (I := I) (M := M) S T s)
        (Set.Icc (0 : Real) h) ∧
      ∀ s ∈ Set.Icc (0 : Real) h,
        ‖conjA1 (I := I) (M := M) S T s‖ ≤ (C1 : Real) := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 →L[Real]
        TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hcont : ContinuousOn
      (fun s : Real ↦ conjA1 (I := I) (M := M) S T s)
      (Set.Icc (0 : Real) h) :=
    conjA1_cont (I := I) (M := M) S hS T hreg
  have hnorm : ContinuousOn
      (fun s : Real ↦ ‖conjA1 (I := I) (M := M) S T s‖)
      (Set.Icc (0 : Real) h) :=
    continuous_norm.comp_continuousOn hcont
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let C1 : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨C1, hcont, ?_⟩
  intro s hs
  change ‖conjA1 (I := I) (M := M) S T s‖ ≤ max C 0
  exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem conjCoeff_span
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ t ∈ Set.Icc a b, ∀ x : M,
        |(conjCoeff (I := I) (M := M) S t : M → Real) x| ≤ C := by
  let K : Set (Real × M) := Set.Icc a b ×ˢ (Set.univ : Set M)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc.prod (isCompact_univ (X := M))
  have hcont : ContinuousOn
      (fun p : Real × M =>
        |(conjCoeff (I := I) (M := M) S p.1 : M → Real) p.2|) K := by
    exact ((conjCoeff_joint (I := I) S hS).continuousOn.mono
      (Set.prod_mono hab Set.Subset.rfl)).abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x
  exact (hC ⟨(t, x), ⟨ht, Set.mem_univ x⟩, rfl⟩).trans
    (le_max_left _ _)

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Potential/Span.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Local.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators Interval

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

theorem galerkinVelocity_lift_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ m : Nat, ∃ w : Icc (0 : Real) tau →
        TensorHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 (m : Real),
      Continuous w ∧
        (∀ t, tensorHsInclusion (I := I) (M := M)
            (g := S.family.metric (T : Real)) (r := 0) (s := 0)
            (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
          galerkinLimVelocity hτ.le hlim (t : Real)) ∧
        ∀ t, w t = galerkinLimVelocityCan hτ.le hlim m (t : Real) := by
  classical
  have hnorm :=
    lapHs_norm_on (I := I) (M := M) S.family.metric hS.smoothMetric T hreg
  have hEq :=
    lapHs_A20_on (I := I) (M := M) S.family.metric T hcore
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let K : Set Real := Icc (0 : Real) tau
  let R : Set Real := {s : Real | (T : Real) - s ∈ D.regular}
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s =>
    conjCoeff (I := I) (M := M) S ((T : Real) - s)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKR : K ⊆ R := by
    intro s hs
    change (T : Real) - s ∈ D.regular
    exact hreg s hs
  have hzeta : ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ R) := by
    with_unfolding_all
      exact conjCoeff_rev (I := I) S hS T
  intro m
  obtain ⟨B, hB⟩ := hlim.lim_mass (m + 1 + 2)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hnorm (m + 1)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    scalarPotHs_uniform (I := I) (M := M) q zeta
      (K := K) (S := R) hK hKR hzeta (m + 1)
  have hfac : 0 ≤ 1 + C₂ + C₁ := by positivity
  let C : Real := (1 + C₂ + C₁) * Real.sqrt B
  have hC_nn : 0 ≤ C := by
    exact mul_nonneg hfac (Real.sqrt_nonneg B)
  let W : Icc (0 : Real) tau →
      TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
    fun t => galerkinLimVelocityHs hτ.le hlim (m + 1) t
  have hW_bound (t : Icc (0 : Real) tau) : ‖W t‖ ≤ C := by
    let U : TensorHs (I := I) (M := M) q 0 0
        (((m + 1 : Nat) : Real) + 2) :=
      TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)
        (galerkinLimExt hτ.le hlim (m + 1 + 2) t)
    have hincU : ((m + 1 : Nat) : Real) ≤
        ((m + 1 : Nat) : Real) + 2 := by norm_num
    let Um : TensorHs (I := I) (M := M) q 0 0
        ((m + 1 : Nat) : Real) :=
      tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hincU U
    have hExtSq : ‖galerkinLimExt hτ.le hlim (m + 1 + 2) t‖ ^ 2 ≤ B := by
      rw [galerkinLimExt_mem hτ.le hlim (m + 1 + 2) t.2,
        TensorHs.norm_sq_eq_tsum]
      simpa only [galerkinLimHs] using (hB t t.2).2
    have hUnorm : ‖U‖ = ‖galerkinLimExt hτ.le hlim (m + 1 + 2) t‖ := by
      dsimp only [U]
      exact (TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)).norm_map _
    have hUSq : ‖U‖ ^ 2 ≤ B := by
      rw [hUnorm]
      exact hExtSq
    have hU : ‖U‖ ≤ Real.sqrt B := by
      have hsqrt := Real.sqrt_le_sqrt hUSq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hUm : ‖Um‖ ≤ ‖U‖ := by
      dsimp only [Um]
      exact tensorHsInclusion_norm_le (I := I) (M := M) hincU U
    have hLap :
        ‖tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U‖ ≤ ‖U‖ := by
      simpa only [tensorScaleLaplacian_apply] using
        norm_scaleLaplacianFun_le (I := I) (M := M) U
    have hDiff :
        ‖lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U‖ ≤ C₂ * ‖U‖ := by
      calc
        _ ≤ ‖lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1)‖ * ‖U‖ :=
          (lapDiffHs (I := I) (M := M) q
            (S.family.metric ((T : Real) - t)) (m + 1)).le_opNorm U
        _ ≤ C₂ * ‖U‖ :=
          mul_le_mul_of_nonneg_right (hC₂ t t.2) (norm_nonneg U)
    have hPot :
        ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ ≤
          C₁ * ‖Um‖ := by
      calc
        _ ≤ ‖scalarPotHs (I := I) (M := M) q
              (zeta t) (m + 1)‖ * ‖Um‖ :=
          (scalarPotHs (I := I) (M := M) q
            (zeta t) (m + 1)).le_opNorm Um
        _ ≤ C₁ * ‖Um‖ :=
          mul_le_mul_of_nonneg_right
            (hC₁ t (by simpa only [K] using t.2)) (norm_nonneg Um)
    change ‖
      tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
        lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U +
        scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ ≤ C
    calc
      _ ≤ ‖tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
            lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U‖ +
          ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ :=
        norm_add_le _ _
      _ ≤ (‖tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U‖ +
            ‖lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U‖) +
          ‖scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖U‖ + C₂ * ‖U‖) + C₁ * ‖Um‖ :=
        add_le_add (add_le_add hLap hDiff) hPot
      _ ≤ (‖U‖ + C₂ * ‖U‖) + C₁ * ‖U‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hUm hC₁_nn)
      _ = (1 + C₂ + C₁) * ‖U‖ := by ring
      _ ≤ (1 + C₂ + C₁) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left hU hfac
      _ = C := rfl
  have hW0 (t : Icc (0 : Real) tau) :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ ((m + 1 : Nat) : Real)) (W t) =
        galerkinLimVelocity hτ.le hlim (t : Real) := by
    have hk : (1 : Real) ≤ ((m + 1 : Nat) : Real) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have h0k : (0 : Real) ≤ ((m + 1 : Nat) : Real) :=
      zero_le_one.trans hk
    have hk2 : ((m + 1 : Nat) : Real) ≤
        ((m + 1 : Nat) : Real) + 2 := by norm_num
    have h2k2 : (2 : Real) ≤ ((m + 1 : Nat) : Real) + 2 := by
      linarith
    have h12 : (1 : Real) ≤ 2 := by norm_num
    have h02k : ((0 : Nat) : Real) + 2 ≤
        ((m + 1 : Nat) : Real) + 2 := by
      simpa only [Nat.cast_zero, zero_add] using h2k2
    have h20 : (2 : Real) = ((0 : Nat) : Real) + 2 := by norm_num
    have hzero : ((0 : Nat) : Real) = 0 := by norm_num
    let U₂ : TensorHs (I := I) (M := M) q 0 0 2 :=
      galerkinLimExt hτ.le hlim 2 t
    let U : TensorHs (I := I) (M := M) q 0 0
        (((m + 1 : Nat) : Real) + 2) :=
      TensorHs.castEquiv (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by norm_num : ((m + 1 + 2 : Nat) : Real) =
          ((m + 1 : Nat) : Real) + 2)
        (galerkinLimExt hτ.le hlim (m + 1 + 2) t)
    let Um : TensorHs (I := I) (M := M) q 0 0
        ((m + 1 : Nat) : Real) :=
      tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hk2 U
    have hU2 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h2k2 U = U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i)
        (galerkinLimExt_inc hτ.le hlim
          (show 2 ≤ m + 1 + 2 by omega) t.2)
      simpa only [U, U₂, tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hUm1 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hk Um =
          tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h12 U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simpa only [Um, tensorHsInclusion_coeff_apply] using hi
    have hLap :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0)
              ((m + 1 : Nat) : Real) U) =
          scalarScaleLap (I := I) (M := M) q U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simp only [tensorHsInclusion_coeff_apply] at hi
      simp only [tensorHsInclusion_coeff_apply,
        tensorScaleLaplacian_coeff, scalarScaleLap_coeff]
      rw [hi]
    have hU0 :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h02k U =
          TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h20 U₂ := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0 (2 : Real) =>
          v.coeff i) hU2
      simpa only [tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hinc0 := lapHs_inc (I := I) (M := M) q
      (S.family.metric ((T : Real) - t)) (Nat.zero_le (m + 1))
    have happ := congrArg (fun L => L U) hinc0
    simp only [ContinuousLinearMap.comp_apply] at happ
    have hleft :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U) =
          TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (tensorHsInclusion (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h02k U)) := by
      apply TensorHs.ext
      funext i
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) q 0 0
          ((0 : Nat) : Real) => v.coeff i) happ
      simpa only [tensorHsInclusion_coeff_apply,
        TensorHs.castEquiv_coeff] using hi
    have hDiff :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) (m + 1) U) =
          lapDiffA20 (I := I) (M := M) S.family.metric T t U₂ := by
      calc
        _ = TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (tensorHsInclusion (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h02k U)) := hleft
        _ = TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hzero
            (lapDiffHs (I := I) (M := M) q
              (S.family.metric ((T : Real) - t)) 0
              (TensorHs.castEquiv (I := I) (M := M)
                (g := q) (r := 0) (s := 0) h20 U₂)) := by rw [hU0]
        _ = lapDiffA20 (I := I) (M := M) S.family.metric T t U₂ :=
          hEq t t.2 U₂
    have hPot :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) h0k
            (scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um) =
          scalarPotH0 (I := I) (M := M) q (zeta t)
            (tensorHsInclusion (I := I) (M := M)
              (g := q) (r := 0) (s := 0) h12 U₂) := by
      calc
        _ = scalarPotH0 (I := I) (M := M) q (zeta t)
            (tensorHsInclusion (I := I) (M := M)
              (g := q) (r := 0) (s := 0) hk Um) :=
          scalarPotHs_inc (I := I) (M := M) q (zeta t)
            (m + 1) hk Um
        _ = _ := by rw [hUm1]
    change tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) h0k
      (tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) U +
        lapDiffHs (I := I) (M := M) q
          (S.family.metric ((T : Real) - t)) (m + 1) U +
        scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) Um) =
      galerkinLimVelocity hτ.le hlim t
    rw [map_add, map_add, hLap, hDiff, hPot]
    simp only [galerkinLimVelocity, scalarGalerkinPert, conjA1, zeta, q,
      add_apply, ContinuousLinearMap.comp_apply]
    rw [add_assoc]
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  have hvelCoeffOn
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContinuousOn
        (fun s : Real => (galerkinLimVelocity hτ.le hlim s).coeff i)
        (Icc (0 : Real) tau) := by
    exact (coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (σ := 0) i).continuous.comp_continuousOn
        (galerkinLimVelocity_cont hτ.le hlim)
  have hvelCoeff
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau =>
        (galerkinLimVelocity hτ.le hlim (t : Real)).coeff i) :=
    (hvelCoeffOn i).domRestrict
  have hcoeff
      (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau => (W t).coeff i) := by
    refine (hvelCoeff i).congr ?_
    intro t
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i)
      (hW0 t)
    simpa only [tensorHsInclusion_coeff_apply] using hi.symm
  have hdown := cont_of_coeff (I := I) (M := M) hm W hC_nn hW_bound hcoeff
  let w : Icc (0 : Real) tau →
      TensorHs (I := I) (M := M) q 0 0 (m : Real) := fun t =>
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) hm.le (W t)
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa only [w] using hdown
  · intro t
    apply TensorHs.ext
    funext i
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i)
      (hW0 t)
    simpa only [w, tensorHsInclusion_coeff_apply] using hi
  · intro t
    simp only [w, W, galerkinLimVelocityCan, q]

theorem galerkinExt_deriv_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ m : Nat, ∃ w : Real →
        TensorHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 (m : Real),
      Continuous w ∧
        (∀ t ∈ Icc (0 : Real) tau,
          tensorHsInclusion (I := I) (M := M)
              (g := S.family.metric (T : Real)) (r := 0) (s := 0)
              (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
            galerkinLimVelocity hτ.le hlim t) ∧
        (∀ t ∈ Icc (0 : Real) tau,
          w t = galerkinLimVelocityCan hτ.le hlim m t) ∧
        ∀ t ∈ Ioo (0 : Real) tau,
          HasDerivAt (galerkinLimExt hτ.le hlim m) (w t) t := by
  classical
  have hlift := galerkinVelocity_lift_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  intro m
  obtain ⟨w₀, hw₀, hw₀_eq, hw₀_can⟩ := hlift m
  let w : Real → TensorHs (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 (m : Real) :=
    Set.IccExtend hτ.le w₀
  have hw : Continuous w := by
    simpa only [w] using Continuous.Icc_extend' hw₀
  have hw_mem (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      w t = w₀ ⟨t, ht⟩ := by
    simpa only [w] using Set.IccExtend_of_mem hτ.le w₀ ht
  have hw_eq (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      tensorHsInclusion (I := I) (M := M)
          (g := S.family.metric (T : Real)) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
        galerkinLimVelocity hτ.le hlim t := by
    rw [hw_mem t ht]
    exact hw₀_eq ⟨t, ht⟩
  have hw_can (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      w t = galerkinLimVelocityCan hτ.le hlim m t := by
    rw [hw_mem t ht]
    exact hw₀_can ⟨t, ht⟩
  refine ⟨w, hw, hw_eq, hw_can, ?_⟩
  have h0 : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
  have hftc (r : Real) (hr : r ∈ Icc (0 : Real) tau) :
      galerkinLimExt hτ.le hlim m r =
        galerkinLimExt hτ.le hlim m 0 + ∫ s in (0 : Real)..r, w s := by
    apply TensorHs.ext
    funext i
    have hInt : IntervalIntegrable w volume 0 r :=
      hw.intervalIntegrable _ _
    have hmap := ContinuousLinearMap.intervalIntegral_comp_comm
      (coeffCLM (I := I) (M := M)
        (g := S.family.metric (T : Real)) (r := 0) (s := 0)
        (σ := (m : Real)) i) hInt
    change (∫ s in (0 : Real)..r, (w s).coeff i) =
      (∫ s in (0 : Real)..r, w s).coeff i at hmap
    have hIntEq :
        (∫ s in (0 : Real)..r, (w s).coeff i) =
          ∫ s in (0 : Real)..r, (galerkinLimVelocity hτ.le hlim s).coeff i := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      have hsI : s ∈ Icc (0 : Real) tau :=
        (uIcc_subset_Icc h0 hr) hs
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0 0 => v.coeff i)
        (hw_eq s hsI)
      simpa only [tensorHsInclusion_coeff_apply] using hi
    simp only [galerkinLimExt_mem hτ.le hlim m hr,
      galerkinLimExt_mem hτ.le hlim m h0, galerkinLimHs, TensorHs.add_coeff]
    rw [galerkinLim_mode_ftc hτ hlim r hr i, hlim.lim_initial i, ← hmap, hIntEq]
  intro t ht
  have hwIoo : ContinuousOn w (Ioo (0 : Real) tau) := hw.continuousOn
  have hwAt : ContinuousAt w t := hw.continuousAt
  have hwInt : IntervalIntegrable w volume 0 t :=
    hw.intervalIntegrable _ _
  have hwMeas : StronglyMeasurableAtFilter w (nhds t) volume :=
    hwIoo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hprim : HasDerivAt
      (fun r : Real => ∫ s in (0 : Real)..r, w s) (w t) t :=
    intervalIntegral.integral_hasDerivAt_right hwInt hwMeas hwAt
  have hsum : HasDerivAt
      (fun r : Real => galerkinLimExt hτ.le hlim m 0 +
        ∫ s in (0 : Real)..r, w s) (w t) t :=
    hprim.const_add (galerkinLimExt hτ.le hlim m 0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact hftc r hr

theorem galerkinExt_ode_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ m : Nat, ∀ t ∈ Ioo (0 : Real) tau,
      HasDerivAt (galerkinLimExt hτ.le hlim m)
        (galerkinLimVelocityCan hτ.le hlim m t) t := by
  have hd := galerkinExt_deriv_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  intro m t ht
  obtain ⟨w, _hw, _hw0, hwCan, hwDeriv⟩ := hd m
  have h := hwDeriv t ht
  rw [hwCan t ⟨ht.1.le, ht.2.le⟩] at h
  exact h

theorem galerkinExt_smooth_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ m : Nat, ContDiffOn Real ∞
      (galerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau) := by
  classical
  have hode := galerkinExt_ode_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s =>
    conjCoeff (I := I) (M := M) S ((T : Real) - s)
  have hback : Ioo (0 : Real) tau ⊆
      {s : Real | (T : Real) - s ∈ D.regular} := by
    intro s hs
    exact hreg s ⟨hs.1.le, hs.2.le⟩
  have hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ Ioo (0 : Real) tau) := by
    with_unfolding_all
      exact (conjCoeff_rev (I := I) S hS T).mono
        (Set.prod_mono Set.Subset.rfl hback)
  have hfin : ∀ k : Nat, ∀ m : Nat, ContDiffOn Real k
      (galerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau) := by
    intro k
    induction k with
    | zero =>
        intro m
        apply contDiffOn_zero.mpr
        exact (galerkinLimExt_cont hτ.le hlim m).continuousOn
    | succ k ih =>
        have hvel (m : Nat) : ContDiffOn Real k
            (galerkinLimVelocityCan hτ.le hlim m) (Ioo (0 : Real) tau) := by
          let e := TensorHs.castEquiv (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by norm_num : (((m + 1) + 2 : Nat) : Real) =
              ((m + 1 : Nat) : Real) + 2)
          let U : Real → TensorHs (I := I) (M := M) q 0 0
              (((m + 1 : Nat) : Real) + 2) := fun t =>
            e (galerkinLimExt hτ.le hlim ((m + 1) + 2) t)
          have hU : ContDiffOn Real k U (Ioo (0 : Real) tau) := by
            simpa only [U, Function.comp_def] using
              e.contDiff.comp_contDiffOn (ih ((m + 1) + 2))
          let Jm := tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by norm_num : ((m + 1 : Nat) : Real) ≤
              ((m + 1 : Nat) : Real) + 2)
          let Um : Real → TensorHs (I := I) (M := M) q 0 0
              ((m + 1 : Nat) : Real) := fun t => Jm (U t)
          have hUm : ContDiffOn Real k Um (Ioo (0 : Real) tau) := by
            simpa only [Um, Function.comp_def] using
              Jm.contDiff.comp_contDiffOn hU
          have hfixed : ContDiffOn Real k
              (fun t => tensorScaleLaplacian (I := I) (M := M)
                (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) (U t))
              (Ioo (0 : Real) tau) := by
            simpa only [Function.comp_def] using
              (tensorScaleLaplacian (I := I) (M := M)
                (g := q) (r := 0) (s := 0)
                ((m + 1 : Nat) : Real)).contDiff.comp_contDiffOn hU
          have hdiff : ContDiffOn Real k
              (fun t => lapDiffHs (I := I) (M := M) q
                (S.family.metric ((T : Real) - t)) (m + 1) (U t))
              (Ioo (0 : Real) tau) := by
            simpa only [q] using
              lapHs_dyn_on (I := I) (M := M) S.family.metric hS.smoothMetric T
                hreg (m + 1) k U hU
          have hpot : ContDiffOn Real k
              (fun t => scalarPotHs (I := I) (M := M) q
                (zeta t) (m + 1) (Um t))
              (Ioo (0 : Real) tau) :=
            scalarPot_dyn_fin (I := I) (M := M) q zeta isOpen_Ioo hzeta
              (m + 1) k Um hUm
          have hvhs : ContDiffOn Real k
              (galerkinLimVelocityHs hτ.le hlim (m + 1)) (Ioo (0 : Real) tau) := by
            with_unfolding_all
              exact (hfixed.add hdiff).add hpot
          let Jvel := tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0)
            (by exact_mod_cast Nat.le_succ m :
              (m : Real) ≤ ((m + 1 : Nat) : Real))
          have hcan : ContDiffOn Real k
              (fun t => Jvel (galerkinLimVelocityHs hτ.le hlim (m + 1) t))
              (Ioo (0 : Real) tau) := by
            simpa only [Function.comp_def] using
              Jvel.contDiff.comp_contDiffOn hvhs
          with_unfolding_all
            exact hcan
        intro m
        have hdiff : DifferentiableOn Real (galerkinLimExt hτ.le hlim m)
            (Ioo (0 : Real) tau) := by
          intro t ht
          exact (hode m t ht).differentiableAt.differentiableWithinAt
        have hderiv_cd : ContDiffOn Real k
            (deriv (galerkinLimExt hτ.le hlim m)) (Ioo (0 : Real) tau) := by
          refine (hvel m).congr ?_
          intro t ht
          exact (hode m t ht).deriv
        simp only [Nat.cast_add, Nat.cast_one]
        rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨hdiff, ?_, hderiv_cd⟩
        intro hk
        norm_num at hk
  intro m
  rw [contDiffOn_infty]
  intro k
  exact hfin k m

theorem galerkinJet_mass_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ ⦃a b : Real⦄, 0 < a → a ≤ b → b < tau →
      (∀ i, ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b)) ∧
      ∀ (j m : Nat),
        ∃ B : TensorEigenIdx (I := I) (M := M)
            (S.family.metric (T : Real)) 0 0 → Real,
          Summable B ∧
          ∀ i, ∀ t ∈ Icc a b,
            tensorSobolevWeight (I := I) (M := M) i (m : Real) *
              (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
  classical
  have hsmooth := galerkinExt_smooth_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  intro a b ha hab hb
  have hKsub : Icc a b ⊆ Ioo (0 : Real) tau := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcoeff_smooth (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b) := by
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := S.family.metric (T : Real)) (r := 0) (s := 0)
      (a := ((0 : Nat) : Real)) i
    have hcomp : ContDiffOn Real ∞
        (fun t => L (galerkinLimExt hτ.le hlim 0 t))
        (Ioo (0 : Real) tau) := by
      simpa only [Function.comp_def] using
        L.contDiff.comp_contDiffOn (hsmooth 0)
    have hcoeff_open : ContDiffOn Real ∞
        (fun t => ulim t i) (Ioo (0 : Real) tau) := by
      refine hcomp.congr ?_
      intro t ht
      simpa only [L, q, tensorHsCoeffL_apply] using
        (galerkinLimExt_coeff hτ.le hlim 0 ⟨ht.1.le, ht.2.le⟩ i).symm
    exact hcoeff_open.mono hKsub
  refine ⟨hcoeff_smooth, ?_⟩
  intro j m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]
    nlinarith
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) hmp
  let U : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (galerkinLimExt hτ.le hlim (m + k) t)
  have hU : ContDiffOn Real ∞ U (Ioo (0 : Real) tau) := by
    simpa only [U, Function.comp_def] using
      J.contDiff.comp_contDiffOn (hsmooth (m + k))
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => iteratedDeriv j U t
  have hWopen : ContinuousOn W (Ioo (0 : Real) tau) := by
    have hF : ContinuousOn (iteratedFDeriv Real j U)
        (Ioo (0 : Real) tau) :=
      ContinuousOn.continuousOn_iteratedFDeriv hU isOpen_Ioo
        (by exact_mod_cast le_top)
    have hE :=
      (ContinuousMultilinearMap.piFieldEquiv Real (Fin j)
        (TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p))).symm.continuous
        |>.comp_continuousOn hF
    simpa only [W, iteratedDeriv_eq_equiv_comp, Function.comp_apply] using hE
  have hW : ContinuousOn W (Icc a b) := hWopen.mono hKsub
  let jet : TensorEigenIdx (I := I) (M := M) q 0 0 → Real → Real :=
    fun i t => iteratedDeriv j (fun s => ulim s i) t
  have hjet (i : TensorEigenIdx (I := I) (M := M) q 0 0)
      (t : Real) (ht : t ∈ Icc a b) :
      (W t).coeff i = jet i t := by
    have htO : t ∈ Ioo (0 : Real) tau := hKsub ht
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (a := (m : Real) + p) i
    have hEq : Set.EqOn (fun z => L (U z)) (fun z => ulim z i)
        (Ioo (0 : Real) tau) := by
      intro z hz
      simpa only [L, U, J, q, tensorHsCoeffL_apply,
        tensorHsInclusion_coeff_apply] using
        galerkinLimExt_coeff hτ.le hlim (m + k) ⟨hz.1.le, hz.2.le⟩ i
    have hUt : ContDiffWithinAt Real j U (Ioo (0 : Real) tau) t :=
      (hU t htO).of_le (by exact_mod_cast le_top)
    have hcomm := DifferentialGeometry.Analysis.iteratedDerivWithin_clm_comp
      L hUt (uniqueDiffOn_Ioo (0 : Real) tau) htO
    calc
      (W t).coeff i = L (iteratedDeriv j U t) := by
        simp only [W, L, tensorHsCoeffL_apply]
      _ = L (iteratedDerivWithin j U (Ioo (0 : Real) tau) t) :=
        congrArg L
          (iteratedDerivWithin_of_isOpen (f := U) isOpen_Ioo htO).symm
      _ = iteratedDerivWithin j (fun z => L (U z))
          (Ioo (0 : Real) tau) t := hcomm.symm
      _ = iteratedDerivWithin j (fun z => ulim z i)
          (Ioo (0 : Real) tau) t :=
        iteratedDerivWithin_congr hEq htO
      _ = iteratedDeriv j (fun z => ulim z i) t :=
        iteratedDerivWithin_of_isOpen isOpen_Ioo htO
      _ = jet i t := rfl
  have hneg : Summable (fun i : TensorEigenIdx (I := I) (M := M) q 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i
        (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left,
      neg_inj] using hpsum
  obtain ⟨B, hB, hB_le⟩ :=
    mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc W hW jet
      (fun t ht i => hjet i t ht)
  refine ⟨B, hB, ?_⟩
  intro i t ht
  simpa only [jet] using hB_le i t ht

theorem galerkinJoint_fin_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ ⦃a b : Real⦄, 0 < a → a < b → b < tau → ∀ N : Nat,
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) (N : Nat)
        (fun q : Real × M =>
          scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
            (fun i t => ulim t i) q.1 q.2)
        (Icc a b ×ˢ (Set.univ : Set M)) := by
  classical
  have hjet := galerkinJet_mass_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  intro a b ha hab hb N
  let a₀ : Real := a / 2
  let b₀ : Real := (b + tau) / 2
  have ha₀ : 0 < a₀ := by
    dsimp only [a₀]
    linarith
  have hab₀ : a₀ ≤ b₀ := by
    dsimp only [a₀, b₀]
    linarith
  have hb₀ : b₀ < tau := by
    dsimp only [b₀]
    linarith
  obtain ⟨hcoeff, hmass⟩ := hjet ha₀ hab₀ hb₀
  have hinner : Icc a b ⊆ Ioo a₀ b₀ := by
    intro t ht
    constructor <;> dsimp only [a₀, b₀] <;> linarith [ht.1, ht.2]
  refine scalar_path_recon (I := I) (M := M) q htail hab N
    (fun i t => ulim t i) isOpen_Ioo hinner ?_ ?_
  · intro i
    exact ((hcoeff i).mono Ioo_subset_Icc_self).of_le
      (by exact_mod_cast le_top)
  · intro j _hj m
    obtain ⟨B, hB, hB_le⟩ := hmass j m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    exact hB_le i t (Ioo_subset_Icc_self (hinner ht))

theorem galerkinJoint_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
      (fun q : Real × M =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i t => ulim t i) q.1 q.2)
      (Ioo (0 : Real) tau ×ˢ (Set.univ : Set M)) := by
  have hfin := galerkinJoint_fin_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  rw [contMDiffOn_infty]
  intro N p hp
  let a : Real := p.1 / 2
  let b : Real := (p.1 + tau) / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [hp.1.1]
  have hab : a < b := by
    dsimp only [a, b]
    linarith [hp.1.2]
  have hb : b < tau := by
    dsimp only [b]
    linarith [hp.1.2]
  have hat : a < p.1 := by
    dsimp only [a]
    linarith [hp.1.1]
  have htb : p.1 < b := by
    dsimp only [b]
    linarith [hp.1.2]
  have hpab : p ∈ Icc a b ×ˢ (Set.univ : Set M) :=
    ⟨⟨hat.le, htb.le⟩, Set.mem_univ _⟩
  have hnhds : Icc a b ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hat htb) univ_mem
  exact ((hfin ha hab hb N) p hpab).contMDiffAt hnhds |>.contMDiffWithinAt

theorem galerkinPde_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    ∀ t ∈ Ioo (0 : Real) tau, ∀ x : M,
      HasDerivAt
        (fun s =>
          scalarSpecSum (I := I) (M := M)
            (S.family.metric (T : Real))
            (fun i r => ulim r i) s x)
        (laplacianAt (I := I) (flowG (I := I) S) ((T : Real) - t)
            (scalarSpecSum (I := I) (M := M)
              (S.family.metric (T : Real))
              (fun i r => ulim r i) t) x +
          (conjCoeff (I := I) (M := M) S ((T : Real) - t) : M → Real) x *
            scalarSpecSum (I := I) (M := M)
              (S.family.metric (T : Real))
              (fun i r => ulim r i) t x) t := by
  classical
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  have hjet := galerkinJet_mass_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  have hlift := galerkinVelocity_lift_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  obtain ⟨w, _hwcont, hw0, hwcan⟩ := hlift 0
  intro t ht x
  have htTau : t ∈ Icc (0 : Real) tau := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨U, hUall, hscalar⟩ :=
    galerkinLim_slice_cc (I := I) (M := M) hτ.le hlim htTau
  let f : M → Real :=
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f := by
    exact TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) U.toSection
  have hscalar' :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => ulim s i) t = f := by
    simpa only [q, f] using hscalar
  let h : SmoothRiemannianMetric I M := S.family.metric ((T : Real) - t)
  let zeta : C^∞⟮I, M; Real⟯ :=
    conjCoeff (I := I) (M := M) S ((T : Real) - t)
  let W : SmoothCcTensor q 0 0 :=
    rawTensorConnLapSmooth (I := I) q 0 0 U +
      scalarLapDiffCc (I := I) q h U +
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
          (I := I) (M := M) q 0 0 zeta U
  let U3 : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    ccTensorToHs (I := I) (M := M) q 0 (((1 : Nat) : Real) + 2) U
  let U1 : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) U
  let Ubar : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 + 2 : Nat) : Real) = ((1 : Nat) : Real) + 2)
      (galerkinLimExt hτ.le hlim (1 + 2) t)
  let U1bar : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 : Nat) : Real) ≤ ((1 : Nat) : Real) + 2) Ubar
  have hUbar : Ubar = U3 := by
    apply TensorHs.ext
    funext i
    simp only [Ubar, TensorHs.castEquiv_coeff]
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0
          (((1 + 2 : Nat) : Real)) => v.coeff i)
      (hUall (1 + 2))
    simpa only [U3, q, ccTensorToHs_coeff] using hi.symm
  have hU1bar : U1bar = U1 := by
    apply TensorHs.ext
    funext i
    simp only [U1bar, tensorHsInclusion_coeff_apply]
    rw [hUbar]
    simp only [U3, U1, ccTensorToHs_coeff]
  have hlapCore :
      tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (rawTensorConnLapSmooth (I := I) q 0 0 U) := by
    simpa only [U3] using
      tensorScaleLaplacian_apply_ccTensorToHs (I := I) (M := M) q ((1 : Nat) : Real) U
  have hdiffCore :
      lapDiffHs (I := I) (M := M) q h 1 U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (scalarLapDiffCc (I := I) q h U) := by
    simpa only [q, h, U3] using
      lapDiffHs_apply_ccTensorToHs (I := I) (M := M) q h 1 U
  have hpotCore :
      scalarPotHs (I := I) (M := M) q zeta 1 U1 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
            (I := I) (M := M) q 0 0 zeta U) := by
    simpa only [U1] using
      scalarPotHs_apply_ccTensorToHs (I := I) (M := M) q zeta 1 U
  have hvelExpand :
      galerkinLimVelocityHs hτ.le hlim 1 t =
        tensorScaleLaplacian (I := I) (M := M)
            (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) Ubar +
          lapDiffHs (I := I) (M := M) q h 1 Ubar +
          scalarPotHs (I := I) (M := M) q zeta 1 U1bar := by
    rfl
  have hW1 :
      ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W =
        galerkinLimVelocityHs hτ.le hlim 1 t := by
    calc
      _ = ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (rawTensorConnLapSmooth (I := I) q 0 0 U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (scalarLapDiffCc (I := I) q h U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                (I := I) (M := M) q 0 0 zeta U) := by
              simp only [W, ccTensorToHs_add]
      _ = tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 +
            lapDiffHs (I := I) (M := M) q h 1 U3 +
            scalarPotHs (I := I) (M := M) q zeta 1 U1 := by
              rw [← hlapCore, ← hdiffCore, ← hpotCore]
      _ = _ := by
        rw [← hUbar, ← hU1bar]
        exact hvelExpand.symm
  let J10 := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : ((0 : Nat) : Real) ≤ ((1 : Nat) : Real))
  have hcan :
      J10 (ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W) =
        galerkinLimVelocityCan hτ.le hlim 0 t := by
    have hz := congrArg J10 hW1
    simpa only [J10, galerkinLimVelocityCan, q] using hz
  let tt : Icc (0 : Real) tau := ⟨t, htTau⟩
  have hWcoeff (i : TensorEigenIdx (I := I) (M := M) q 0 0) :
      tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2 W) i =
        (galerkinLimVelocity hτ.le hlim t).coeff i := by
    have h1 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) hcan
    have h2 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) (hwcan tt)
    have h3 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 (0 : Real) =>
        z.coeff i) (hw0 tt)
    calc
      _ = (ccTensorToHs (I := I) (M := M) q 0
          ((1 : Nat) : Real) W).coeff i := by
        simpa only [hc] using
          (ccTensorToHs_coeff (I := I) (M := M) q 0
            ((1 : Nat) : Real) W i).symm
      _ = (galerkinLimVelocityCan hτ.le hlim 0 t).coeff i := by
        simpa only [J10, tensorHsInclusion_coeff_apply] using h1
      _ = (w tt).coeff i := by
        simpa only [tt] using h2.symm
      _ = (galerkinLimVelocity hτ.le hlim t).coeff i := by
        simpa only [tt, tensorHsInclusion_coeff_apply] using h3
  let a : Real := t / 2
  let b : Real := (t + tau) / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [ht.1]
  have hab : a < b := by
    dsimp only [a, b]
    linarith [ht.2]
  have hb : b < tau := by
    dsimp only [b]
    linarith [ht.2]
  obtain ⟨_hcoeff, hmass⟩ := hjet ha hab.le hb
  have hIcc : Icc a b ⊆ Ioo (0 : Real) tau := by
    intro s hs
    exact ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have htIcc : t ∈ Icc a b := by
    constructor <;> dsimp only [a, b] <;> linarith [ht.1, ht.2]
  have hat : a < t := by
    dsimp only [a]
    linarith [ht.1]
  have htb : t < b := by
    dsimp only [b]
    linarith [ht.2]
  have hmass1 : ∀ j : Nat, j ≤ 1 → ∀ m : Nat,
      ∃ B : TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧
        ∀ i s, s ∈ Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun r => ulim r i) s) ^ 2 ≤ B i := by
    intro j _hj m
    simpa only [q] using hmass j m
  have hderiv :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x) t := by
    exact (scalarSpec_d1 (I := I) (M := M) q htail hab
      (fun i r => ulim r i) isOpen_Ioo hIcc
      (fun i => galerkinLim_mode_c1 hτ hlim i) hmass1 x htIcc).hasDerivAt
        (Icc_mem_nhds hat htb)
  have hderivSeries :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x =
        scalarSpecSum (I := I) (M := M) q
          (fun i _ => (galerkinLimVelocity hτ.le hlim t).coeff i) t x := by
    unfold scalarSpecSum
    apply tsum_congr
    intro i
    change deriv (fun r => ulim r i) t * _ =
      (galerkinLimVelocity hτ.le hlim t).coeff i * _
    rw [(galerkinLim_mode_deriv hτ hlim ht i).deriv]
  have hseriesW :
      scalarSpecSum (I := I) (M := M) q
          (fun i _ => (galerkinLimVelocity hτ.le hlim t).coeff i) t x =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x := by
    calc
      _ = scalarSpecSum (I := I) (M := M) q
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 W) i) 0 x := by
              unfold scalarSpecSum
              apply tsum_congr
              intro i
              change (galerkinLimVelocity hτ.le hlim t).coeff i * _ =
                tensorL2Coeff (I := I) (M := M) hc
                  (SmoothCcTensor.toL2 W) i * _
              rw [hWcoeff i]
      _ = _ := congrFun (scalarSpec_cc (I := I) (M := M) q W) x
  have htime :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x) t :=
    hderiv.congr_deriv (hderivSeries.trans hseriesW)
  have hWscalar :
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x =
        ΔG (I := I) h ⟨_, hf⟩ x + (zeta : M → Real) x * f x := by
    simp only [W, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
      Pi.add_apply, rawLap_cc_scalar (I := I) (M := M) q U x,
      scalarLapDiff_eq (I := I) (M := M) q h U x,
      DifferentialGeometry.Analysis.Sobolev.scalar0_smul_cc
        (I := I) (M := M) q zeta U x, f]
    ring
  have hlap :
      laplacianAt (I := I) (flowG (I := I) S) ((T : Real) - t) f x =
        ΔG (I := I) h ⟨_, hf⟩ x := by
    simpa only [h, flowG, SolutionOn.family] using
      (laplacianAt_eq_delta (I := I) (M := M)
        (flowG (I := I) S) ((T : Real) - t) hf (by rfl) x)
  refine htime.congr_deriv ?_
  rw [hscalar', hlap]
  simpa only [zeta] using hWscalar

theorem gallim_on
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hS : IsSolutionOn (I := I) S) (hτ : 0 < tau)
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (S.family.metric (T : Real)) 0 0)
            (lapDiffA20 (I := I) (M := M) S.family.metric T s v.1) =
          lapDiffCore (I := I) (M := M) (S.family.metric (T : Real))
            (S.family.metric ((T : Real) - s)) v) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau hτ.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun s x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
      (fun s x =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i r => ulim r i) s x) := by
  have hjoint := galerkinJoint_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  have hcont := galerkinLim_joint_cont (I := I) (M := M) hτ hlim
  have hpde := galerkinPde_on (I := I) (M := M)
    hS hτ hlim hreg hcore
  refine
    { jointSmooth := hjoint
      jointCont := hcont
      sliceSmooth := ?_
      equation := ?_ }
  · intro s hs
    change s ∈ Icc (0 : Real) tau at hs
    obtain ⟨U, _hU, hscalar⟩ :=
      galerkinLim_slice_cc (I := I) (M := M) hτ.le hlim hs
    rw [hscalar]
    exact TensorRSField.scalar0_smooth
      (n := (∞ : WithTop ℕ∞)) U.toSection
  · intro s hs x
    change s ∈ Ioo (0 : Real) tau at hs
    simpa only [laplacianAt, reverseFamily] using hpde s hs x

theorem gallim_pos_on
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Icc a b ⊆ D.regular)
    (T : D.RegularTime) (hT : (T : Real) ∈ Icc a b)
    {tau : Real} (hτ : 0 < tau) (hleft : a ≤ (T : Real) - tau)
    {u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0}
    {V : Nat → Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → TensorEigenIdx (I := I) (M := M)
      (S.family.metric (T : Real)) 0 0 → Real}
    (hlim : IsConjGalerkinSubseq (I := I) (M := M)
      S T tau u0 V phi ulim)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau hτ.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun s x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
      (fun s x =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i r => ulim r i) s x))
    (hinit : ∀ x : M,
      0 < TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection x) :
    ∀ s ∈ Icc (0 : Real) tau, ∀ x : M,
      0 < scalarSpecSum (I := I) (M := M)
        (S.family.metric (T : Real)) (fun i r => ulim r i) s x := by
  obtain ⟨C, _hCnn, hC⟩ := conjCoeff_span (I := I) (M := M) S hS hab
  have hvar (s : Real) (hs : s ∈ Icc (0 : Real) tau) :
      (T : Real) - s ∈ Icc a b := by
    constructor <;> linarith [hs.1, hs.2, hT.1, hT.2]
  have hV : ∀ s : Real, s ∈ Icc (0 : Real) tau → ∀ x : M,
      |(conjCoeff (I := I) (M := M) S
        ((T : Real) - s) : M → Real) x| ≤ C := by
    intro s hs x
    exact hC ((T : Real) - s) (hvar s hs) x
  have huinit : ∀ x : M,
      0 < scalarSpecSum (I := I) (M := M)
        (S.family.metric (T : Real)) (fun i r => ulim r i) 0 x := by
    intro x
    rw [galerkinLim_initial (I := I) (M := M) hlim]
    exact hinit x
  exact DifferentialGeometry.Analysis.Parabolic.heat_pot_pos
    (I := I) (M := M)
    (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
    hτ.le
    (fun s x =>
      (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
    (fun s x =>
      scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
        (fun i r => ulim r i) s x)
    hu C hV huinit

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Local.lean ======
