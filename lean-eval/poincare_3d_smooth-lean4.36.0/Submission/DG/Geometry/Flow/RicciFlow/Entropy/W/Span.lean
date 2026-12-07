-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Manifold/Embedding/Intrinsic.lean, DifferentialGeometry/Analysis/Sobolev/Manifold/LogSobolev.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/FiniteSpan.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/LowerBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/WeightedHessian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Monotonicity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/WSpan.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Critical/Span.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Span.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Span.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.ComponentNormBound
import Submission.DG.Analysis.Integration.L2.Basic
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Analysis.Integration.EntropyJensen
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.UniformBound
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Gradient
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Estimate
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Drift
import Submission.DG.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.F.Variation.WeightedCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Submission.DG.Analysis.Integration.Measure.Family.LocalVariation
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Local
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Potential.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Variation.Flow
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Scalar.Potential.Pairing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/Embedding/Intrinsic.lean ======
section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Sobolev

noncomputable section

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

theorem sobolev_intrinsic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (g : SmoothRiemannianMetric I M)
    {p : Real} (hp_one : 1 ≤ p) (hp_dim : p < (Module.finrank Real E : Real)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        eLpNorm u
            (ENNReal.ofReal
              ((Module.finrank Real E : Real) * p /
                ((Module.finrank Real E : Real) - p)))
            (riemannianVolumeMeasure I M g) ≤
          ENNReal.ofReal C *
            (eLpNorm u (ENNReal.ofReal p) (riemannianVolumeMeasure I M g) +
              eLpNorm (fun x : M => Real.sqrt
                  (g.inner x
                    (gradFun (I := I) g u x)
                    (gradFun (I := I) g u x)))
                (ENNReal.ofReal p) (riemannianVolumeMeasure I M g)) := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hp_enn : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp_one
  obtain ⟨Cs, hCs, hs⟩ :=
    Chart.sobolev_closed (I := I) (M := M) g hp_one hp_dim
  obtain ⟨Cr, hCr, hr⟩ :=
    EquivalenceReverse.wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform
      (I := I) (M := M) g hp_enn ENNReal.ofReal_ne_top
  refine ⟨Cs * Cr, mul_nonneg hCs hCr, ?_⟩
  intro u hu
  have hmem :
      Chart.MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) u :=
    Equivalence.MemWkpChart_of_contMDiff (I := I) (M := M) hp_enn hu
  calc
    eLpNorm u
          (ENNReal.ofReal
            ((Module.finrank Real E : Real) * p /
              ((Module.finrank Real E : Real) - p)))
          (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal Cs *
          Chart.wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) u :=
      hs hu.continuous.measurable hmem
    _ ≤ ENNReal.ofReal Cs *
        (ENNReal.ofReal Cr *
          (eLpNorm u (ENNReal.ofReal p) (riemannianVolumeMeasure I M g) +
            eLpNorm (fun x : M => Real.sqrt
                (g.inner x
                  (gradFun (I := I) g u x)
                  (gradFun (I := I) g u x)))
              (ENNReal.ofReal p) (riemannianVolumeMeasure I M g))) :=
      mul_le_mul_right (hr hu) _
    _ = ENNReal.ofReal (Cs * Cr) *
        (eLpNorm u (ENNReal.ofReal p) (riemannianVolumeMeasure I M g) +
          eLpNorm (fun x : M => Real.sqrt
              (g.inner x
                (gradFun (I := I) g u x)
                (gradFun (I := I) g u x)))
            (ENNReal.ofReal p) (riemannianVolumeMeasure I M g)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hCs]


theorem sobolev_lpNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (g : SmoothRiemannianMetric I M)
    {p : Real} (hp_one : 1 ≤ p) (hp_dim : p < (Module.finrank Real E : Real)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        lpNorm u
            (ENNReal.ofReal
              ((Module.finrank Real E : Real) * p /
                ((Module.finrank Real E : Real) - p)))
            (riemannianVolumeMeasure I M g) ≤
          C *
            (lpNorm u (ENNReal.ofReal p) (riemannianVolumeMeasure I M g) +
              lpNorm (fun x : M => Real.sqrt
                  (g.inner x
                    (gradFun (I := I) g u x)
                    (gradFun (I := I) g u x)))
                (ENNReal.ofReal p) (riemannianVolumeMeasure I M g)) := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let q := ENNReal.ofReal
    ((Module.finrank Real E : Real) * p /
      ((Module.finrank Real E : Real) - p))
  obtain ⟨C, hC, hSob⟩ := sobolev_intrinsic (I := I) (M := M) g hp_one hp_dim
  refine ⟨C, hC, ?_⟩
  intro u hu
  let gradNorm : M -> Real := fun x => Real.sqrt
    (g.inner x
      (gradFun (I := I) g u x)
      (gradFun (I := I) g u x))
  have hgrad_cont : Continuous gradNorm := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨_, hu⟩) (gradG (I := I) g ⟨_, hu⟩)
    have hinner' : Continuous (fun x ↦
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x)) :=
      hinner.congr (fun _ ↦ rfl)
    exact Real.continuous_sqrt.comp hinner'
  have hu_mem : MemLp u (ENNReal.ofReal p) μ := by
    exact hu.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_mem : MemLp gradNorm (ENNReal.ofReal p) μ := by
    exact hgrad_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright_ne :
      ENNReal.ofReal C *
          (eLpNorm u (ENNReal.ofReal p) μ +
            eLpNorm gradNorm (ENNReal.ofReal p) μ) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.2
        ⟨hu_mem.eLpNorm_ne_top, hgrad_mem.eLpNorm_ne_top⟩)
  have hreal := ENNReal.toReal_mono hright_ne (hSob hu)
  simpa only [q, μ, gradNorm, ENNReal.toReal_mul, ENNReal.toReal_add,
      ENNReal.toReal_ofReal hC,
      ENNReal.toReal_add hu_mem.eLpNorm_ne_top hgrad_mem.eLpNorm_ne_top,
      toReal_eLpNorm,
      toReal_eLpNorm] using hreal

theorem sobolev_two_lpNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank Real E : Real)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        lpNorm u
            (ENNReal.ofReal
              ((Module.finrank Real E : Real) * 2 /
                ((Module.finrank Real E : Real) - 2)))
            (riemannianVolumeMeasure I M g) ≤
          C *
            (lpNorm u 2 (riemannianVolumeMeasure I M g) +
              lpNorm (fun x : M => Real.sqrt
                  (g.inner x
                    (gradFun (I := I) g u x)
                    (gradFun (I := I) g u x)))
                2 (riemannianVolumeMeasure I M g)) := by
  let _ : NeZero (Module.finrank Real E) := ⟨by
    intro hzero
    simp only [hzero, Nat.cast_zero] at hdim
    linarith⟩
  simpa only [ENNReal.ofReal_ofNat] using
    sobolev_lpNorm (I := I) (M := M) g (p := (2 : Real)) (by norm_num) hdim

theorem sq_sobolev_two_lpNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank Real E : Real)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        lpNorm u
              (ENNReal.ofReal
                ((Module.finrank Real E : Real) * 2 /
                  ((Module.finrank Real E : Real) - 2)))
              (riemannianVolumeMeasure I M g) ^ 2 ≤
          2 * C ^ 2 *
            (lpNorm u 2 (riemannianVolumeMeasure I M g) ^ 2 +
              lpNorm (fun x : M => Real.sqrt
                  (g.inner x
                    (gradFun (I := I) g u x)
                    (gradFun (I := I) g u x)))
                2 (riemannianVolumeMeasure I M g) ^ 2) := by
  obtain ⟨C, hC, hSob⟩ := sobolev_two_lpNorm (I := I) (M := M) g hdim
  refine ⟨C, hC, ?_⟩
  intro u hu
  let A := lpNorm u
    (ENNReal.ofReal
      ((Module.finrank Real E : Real) * 2 /
        ((Module.finrank Real E : Real) - 2)))
    (riemannianVolumeMeasure I M g)
  let B := lpNorm u 2 (riemannianVolumeMeasure I M g)
  let D := lpNorm (fun x : M => Real.sqrt
      (g.inner x
        (gradFun (I := I) g u x)
        (gradFun (I := I) g u x)))
    2 (riemannianVolumeMeasure I M g)
  have hA : 0 ≤ A := lpNorm_nonneg
  have hB : 0 ≤ B := lpNorm_nonneg
  have hD : 0 ≤ D := lpNorm_nonneg
  have hmain : A ≤ C * (B + D) := hSob hu
  have hsquare : A ^ 2 ≤ (C * (B + D)) ^ 2 := by
    nlinarith
  have hadd : (B + D) ^ 2 ≤ 2 * (B ^ 2 + D ^ 2) := by
    nlinarith [sq_nonneg (B - D)]
  dsimp only [A, B, D] at hsquare ⊢
  calc
    _ ≤ (C * (B + D)) ^ 2 := hsquare
    _ = C ^ 2 * (B + D) ^ 2 := by ring
    _ ≤ C ^ 2 * (2 * (B ^ 2 + D ^ 2)) := by gcongr
    _ = 2 * C ^ 2 * (B ^ 2 + D ^ 2) := by ring

theorem sobolev_two_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 < (Module.finrank Real E : Real)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        lpNorm u
              (ENNReal.ofReal
                ((Module.finrank Real E : Real) * 2 /
                  ((Module.finrank Real E : Real) - 2)))
              (riemannianVolumeMeasure I M g) ^ 2 ≤
          2 * C ^ 2 *
            ((∫ x, u x ^ 2 ∂(riemannianVolumeMeasure I M g)) +
              ∫ x, g.inner x
                  (gradFun (I := I) g u x)
                  (gradFun (I := I) g u x)
                ∂(riemannianVolumeMeasure I M g)) := by
  classical
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨C, hC, hSob⟩ := sq_sobolev_two_lpNorm (I := I) (M := M) g hdim
  refine ⟨C, hC, ?_⟩
  intro u hu
  let μ := riemannianVolumeMeasure I M g
  let gradNorm : M -> Real := fun x => Real.sqrt
    (g.inner x
      (gradFun (I := I) g u x)
      (gradFun (I := I) g u x))
  have hu_l2 : lpNorm u 2 μ ^ 2 = ∫ x, u x ^ 2 ∂μ :=
    DifferentialGeometry.Integral.L2.lpNorm_two_sq_eq_integral_sq
      hu.continuous.aestronglyMeasurable
  have hgrad_cont : Continuous gradNorm := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨u, hu⟩) (gradG (I := I) g ⟨u, hu⟩)
    have hinner' : Continuous (fun x ↦
        g.inner x (gradFun (I := I) g u x) (gradFun (I := I) g u x)) :=
      hinner.congr (fun _ ↦ rfl)
    exact Real.continuous_sqrt.comp hinner'
  have hgrad_l2 : lpNorm gradNorm 2 μ ^ 2 =
      ∫ x, g.inner x
          (gradFun (I := I) g u x)
          (gradFun (I := I) g u x) ∂μ := by
    rw [DifferentialGeometry.Integral.L2.lpNorm_two_sq_eq_integral_sq
      hgrad_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    dsimp only [gradNorm]
    rw [Real.sq_sqrt]
    exact DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) g x _
  have hmain := hSob hu
  change lpNorm u
        (ENNReal.ofReal
          ((Module.finrank Real E : Real) * 2 /
            ((Module.finrank Real E : Real) - 2))) μ ^ 2 ≤ _
  simpa only [μ, gradNorm, hu_l2, hgrad_l2] using hmain

end

end DifferentialGeometry.Analysis.Sobolev
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/Embedding/Intrinsic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Manifold/LogSobolev.lean ======
section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Sobolev

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration
open scoped Manifold ContDiff ENNReal


theorem logSobolev_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 3)
    (tauMax : Real) :
    ∃ L : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {v : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ v ->
        (∀ x : M, 0 < v x) ->
        (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ->
        (∫ x, v x ^ 2 * Real.log (v x ^ 2)
            ∂(riemannianVolumeMeasure I M g)) ≤
          2 * tau *
              (∫ x, g.inner x
                  (gradFun (I := I) g v x)
                  (gradFun (I := I) g v x)
                ∂(riemannianVolumeMeasure I M g)) -
            ((3 : Real) / 2) * Real.log tau + L := by
  classical
  let _ : NeZero (Module.finrank Real E) := ⟨by rw [hdim]; norm_num⟩
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hpdim : (2 : Real) < (Module.finrank Real E : Real) := by
    norm_num [hdim]
  obtain ⟨C, hC, hSob⟩ :=
    sobolev_lpNorm (I := I) (M := M) g (p := (2 : Real)) (by norm_num) hpdim
  let C0 := max 1 C
  have hC0 : 0 < C0 := by
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  refine ⟨3 * Real.log C0 + ((3 : Real) / 2) * Real.log 2 +
      ((3 : Real) / 2) * tauMax - (3 : Real) / 2, ?_⟩
  intro tau htau v hv hpos hmass
  have htau0 : 0 < tau := htau.1
  have htau_le : tau ≤ tauMax := htau.2
  let gradNorm : M -> Real := fun x => Real.sqrt
    (g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x))
  let energy : M -> Real := fun x =>
    g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x)
  let A : Real := ∫ x, energy x ∂μ
  have henergy0 (x : M) : 0 ≤ energy x := by
    by_cases hzero : gradFun (I := I) g v x = 0
    · change 0 ≤ g.inner x
        (gradFun (I := I) g v x) (gradFun (I := I) g v x)
      rw [hzero]
      simpa only [map_zero] using (le_refl (0 : Real))
    · exact (g.pos x (gradFun (I := I) g v x) hzero).le
  have hA0 : 0 ≤ A := integral_nonneg henergy0
  have hmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [μ] using hmass
  have hmass_pow : (∫ x, v x ^ (2 : Real) ∂μ) = 1 := by
    calc
      (∫ x, v x ^ (2 : Real) ∂μ) = ∫ x, v x ^ (2 : Nat) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact Real.rpow_natCast (v x) 2
      _ = 1 := hmass'
  have hgrad_cont : Continuous gradNorm := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨_, hv⟩) (gradG (I := I) g ⟨_, hv⟩)
    have hinner' : Continuous (fun x ↦
        g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x)) :=
      hinner.congr (fun _ ↦ rfl)
    exact Real.continuous_sqrt.comp hinner'
  have hv_mem2 : MemLp v (2 : ENNReal) μ := by
    exact hv.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv_mem6 : MemLp v (6 : ENNReal) μ := by
    exact hv.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_mem2 : MemLp gradNorm (2 : ENNReal) μ := by
    exact hgrad_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv2 : Integrable (fun x => v x ^ 2) μ := by
    exact (hv.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlog : Integrable (fun x => v x ^ 2 * Real.log (v x)) μ := by
    have hlogv : Continuous (fun x => Real.log (v x)) :=
      hv.continuous.log fun x => (hpos x).ne'
    exact ((hv.continuous.pow 2).mul hlogv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmom : Integrable (fun x => v x ^ (6 : Real)) μ := by
    have hpow : Integrable (fun x => v x ^ (6 : Nat)) μ :=
      (hv.continuous.pow 6).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine hpow.congr ?_
    filter_upwards with x
    exact (Real.rpow_natCast (v x) 6).symm
  have hlp2 : lpNorm v (2 : ENNReal) μ = 1 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.continuous.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
    rw [hmass_pow]
    norm_num
  have hgrad_sq : (∫ x, ‖gradNorm x‖ ^ (2 : Real) ∂μ) = A := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      (Real.sqrt (energy x)) ^ (2 : Real) =
          (Real.sqrt (energy x)) ^ (2 : Nat) := Real.rpow_natCast _ 2
      _ = energy x := Real.sq_sqrt (henergy0 x)
  have hgrad_lp2 : lpNorm gradNorm (2 : ENNReal) μ = Real.sqrt A := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hgrad_cont.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [hgrad_sq]
    norm_num [Real.sqrt_eq_rpow]
  have hlp6_moment :
      lpNorm v (6 : ENNReal) μ =
        (∫ x, v x ^ (6 : Real) ∂μ) ^ ((6 : Real)⁻¹) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.continuous.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
    norm_num
  have hmoment0 : 0 ≤ ∫ x, v x ^ (6 : Real) ∂μ := by
    exact integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _
  have hmoment_eq :
      (∫ x, v x ^ (6 : Real) ∂μ) = (lpNorm v (6 : ENNReal) μ) ^ 6 := by
    rw [hlp6_moment]
    exact (Real.rpow_inv_natCast_pow hmoment0 (by norm_num : (6 : Nat) ≠ 0)).symm
  have hentropy := entropy_le_moment μ (q := (6 : Real)) (by norm_num)
    (Filter.Eventually.of_forall hpos) hv2 hmass' hlog hmom
  rw [hmoment_eq] at hentropy
  rw [Real.log_pow (lpNorm v (6 : ENNReal) μ) 6] at hentropy
  have hentropy' :
      (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
        3 * Real.log (lpNorm v (6 : ENNReal) μ) := by
    exact hentropy.trans_eq (by ring)
  have hSob' := hSob hv
  norm_num [hdim] at hSob'
  change lpNorm v (6 : ENNReal) μ ≤
    C * (lpNorm v (2 : ENNReal) μ + lpNorm gradNorm (2 : ENNReal) μ) at hSob'
  rw [hlp2, hgrad_lp2] at hSob'
  have hfactor0 : 0 ≤ 1 + Real.sqrt A := by positivity
  have hSob0 :
      lpNorm v (6 : ENNReal) μ ≤ C0 * (1 + Real.sqrt A) := by
    exact hSob'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hfactor0)
  have hv_ne : ¬v =ᵐ[μ] (0 : M -> Real) := by
    intro hzero
    have hsquare : (fun x => v x ^ 2) =ᵐ[μ] (0 : M -> Real) := by
      filter_upwards [hzero] with x hx
      simp [hx]
    have hz := integral_congr_ae hsquare
    have hz0 : (∫ x, v x ^ 2 ∂μ) = 0 := by
      simpa using hz
    rw [hmass'] at hz0
    norm_num at hz0
  have hlp6pos : 0 < lpNorm v (6 : ENNReal) μ := by
    have hne : lpNorm v (6 : ENNReal) μ ≠ 0 := by
      exact (lpNorm_eq_zero hv_mem6 (by norm_num)).not.mpr hv_ne
    exact lt_of_le_of_ne lpNorm_nonneg (Ne.symm hne)
  have hlogSob :
      Real.log (lpNorm v (6 : ENNReal) μ) ≤
        Real.log (C0 * (1 + Real.sqrt A)) :=
    Real.log_le_log hlp6pos hSob0
  have hentropyB :
      (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
        3 * Real.log (C0 * (1 + Real.sqrt A)) := by
    exact hentropy'.trans (mul_le_mul_of_nonneg_left hlogSob (by norm_num))
  have hsquare_le : (1 + Real.sqrt A) ^ 2 ≤ 2 * (1 + A) := by
    nlinarith only [Real.sq_sqrt hA0, sq_nonneg (Real.sqrt A - 1)]
  have hlog_square :
      2 * Real.log (1 + Real.sqrt A) ≤
        Real.log 2 + Real.log (1 + A) := by
    have h := Real.log_le_log (sq_pos_of_pos (by positivity)) hsquare_le
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h
    norm_num at h ⊢
    exact h
  have hlog_scale :
      Real.log (1 + A) ≤ tau * (1 + A) - 1 - Real.log tau := by
    have h := Real.log_le_sub_one_of_pos
      (mul_pos htau0 (by positivity : 0 < 1 + A))
    rw [Real.log_mul htau0.ne' (by positivity : (1 + A) ≠ 0)] at h
    linarith
  rw [Real.log_mul hC0.ne' (by positivity : (1 + Real.sqrt A) ≠ 0)] at hentropyB
  change (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
    2 * tau * A - ((3 : Real) / 2) * Real.log tau +
      (3 * Real.log C0 + ((3 : Real) / 2) * Real.log 2 +
        ((3 : Real) / 2) * tauMax - (3 : Real) / 2)
  nlinarith only [hentropyB, hlog_square, hlog_scale, htau_le,
    mul_nonneg htau0.le hA0]

end

end DifferentialGeometry.Analysis.Sobolev
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Manifold/LogSobolev.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/FiniteSpan.lean ======
section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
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

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricDifference_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ((T : ℝ) - s ∈ D.regular) ∧
              metricCauchySchwarzBound (I := I) (g_fam (T : ℝ))
                (ccTensorBilinSymm (I := I) (g_fam (T : ℝ))
                  (metricDifferenceCcTensor (I := I) (M := M)
                    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s))))
                (1 / 4 : ℝ) ∧
              ∀ i x,
                riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ))
                    0 (2 + i) x
                    ((iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 2 i
                      (metricDifferenceCcTensor (I := I) (M := M)
                        (g_fam (T : ℝ))
                        (g_fam ((T : ℝ) - s)))).toSection x) ≤ B i := by
  classical
  obtain ⟨ρ₀, hρ₀, hmetric⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.metric_c1_span
      (I := I) g_fam hG hab (by norm_num : (0 : ℝ) < 1 / 4)
  let ρ : ℝ := min 1 ρ₀
  have hρ : 0 < ρ := lt_min one_pos hρ₀
  have hρone : ρ ≤ 1 := min_le_left _ _
  have hρ₀' : ρ ≤ ρ₀ := min_le_right _ _
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc ((T : ℝ) - h) (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t ↦
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKreg : K ⊆ D.regular := by
    intro t ht
    apply hab
    dsimp only [K] at ht
    exact ⟨hleft.trans ht.1, ht.2.trans hT.2⟩
  have hPjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ ↦ TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M ↦ TensorRSSpace 0 2 I z) p.1
        ((P p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    simpa only [P, q] using metricDifference_joint (I := I) (M := M) g_fam hG q
  obtain ⟨B, hB, hjet⟩ := joint_jet_bdd (I := I) (M := M) q 0 2 P
    hK hKreg hPjoint
  refine ⟨B, hB, ?_⟩
  intro s hs
  have htK : (T : ℝ) - s ∈ K := by
    change (T : ℝ) - h ≤ (T : ℝ) - s ∧ (T : ℝ) - s ≤ T
    constructor <;> linarith [hs.1, hs.2]
  have hvar : (T : ℝ) - s ∈ Set.Icc a b := by
    exact ⟨hleft.trans htK.1, htK.2.trans hT.2⟩
  have hdist : |((T : ℝ) - s) - (T : ℝ)| ≤ ρ₀ := by
    rw [show ((T : ℝ) - s) - (T : ℝ) = -s by ring, abs_neg,
      abs_of_nonneg hs.1]
    exact hs.2.trans (hhρ.trans hρ₀')
  have hsup := hmetric (T : ℝ) hT ((T : ℝ) - s) hvar hdist
  have hbound : metricCauchySchwarzBound (I := I) q
      (ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s))) (1 / 4 : ℝ) := by
    intro y v w
    rw [metricDifference_bilin (I := I) (M := M)]
    have hnorm :
        DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm (I := I) 0
          (g_fam ((T : ℝ) - s)) q q y ≤ 1 / 4 := by
      exact (DifferentialGeometry.CheegerGromovCompactness.derivNorm_le_sup
        (I := I) (K := Set.univ) isCompact_univ (a := 0) (p := 1)
        (by omega) (g_fam ((T : ℝ) - s)) q q (Set.mem_univ y)).trans
        (by simpa only [q] using hsup)
    have heval := DifferentialGeometry.CheegerGromovCompactness.metricDifference_abs_le
      (I := I) (g_fam ((T : ℝ) - s)) q q y v w
    have hfinal :
        |(g_fam ((T : ℝ) - s)).inner y v w - q.inner y v w| ≤
          (1 / 4 : ℝ) * Real.sqrt (q.inner y v v) *
            Real.sqrt (q.inner y w w) :=
      heval.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
    simpa only [q, P, sub_apply] using hfinal
  refine ⟨hab hvar, ?_, ?_⟩
  · simpa only [q, P] using hbound
  · intro i x
    simpa only [q, P] using hjet i ((T : ℝ) - s) htK x

omit [SigmaCompactSpace M] in
theorem scalarFlux_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ i x,
              riemannianFiberNormSq (I := I) (M := M) (g_fam (T : ℝ))
                  1 (1 + i) x
                  ((iteratedCovGrad (I := I) (g_fam (T : ℝ)) 1 1 i
                    (scalarFluxCoeff (I := I) (g_fam (T : ℝ))
                      (g_fam ((T : ℝ) - s)))).toSection x) ≤ B i := by
  classical
  obtain ⟨ρ, hρ, hρone, hspan⟩ := metricDifference_span (I := I) (M := M) g_fam hG hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨J, hJ, hdata⟩ := hspan T hT h hh hhρ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let P : ℝ → SmoothCcTensor q 0 2 := fun t ↦
    metricDifferenceCcTensor (I := I) (M := M) q (g_fam t)
  obtain ⟨C, hC, hflux⟩ :=
    scalarFlux_jet_grid (I := I) (M := M) q (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨fun i ↦
    C i * DifferentialGeometry.Combinatorics.antidiagonalTupleGrid J i,
    fun i ↦ mul_nonneg (hC i)
      (DifferentialGeometry.Combinatorics.antidiagonalTupleGrid_nonneg J hJ i), ?_⟩
  intro s hs i x
  have hsdata := hdata s hs
  have htie : ∀ y v w,
      (g_fam ((T : ℝ) - s)).inner y v w =
        q.inner y v w + ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s)) y v w := by
    intro y v w
    rw [metricDifference_bilin (I := I) (M := M)]
    ring
  have hbound : metricCauchySchwarzBound (I := I) q
      (ccTensorBilinSymm (I := I) q (P ((T : ℝ) - s))) (1 / 4 : ℝ) := by
    simpa only [q, P] using hsdata.2.1
  have hlocal := hflux (g_fam ((T : ℝ) - s)) (P ((T : ℝ) - s)) htie
    (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hbound i x
  have hgrid :
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid
          (fun j ↦ riemannianFiberNormSq (I := I) (M := M) q 0 (2 + j) x
            ((iteratedCovGrad (I := I) q 0 2 j (P ((T : ℝ) - s))).toSection x)) i ≤
        DifferentialGeometry.Combinatorics.antidiagonalTupleGrid J i := by
    rw [DifferentialGeometry.Combinatorics.antidiagonalTupleGrid,
      DifferentialGeometry.Combinatorics.antidiagonalTupleGrid]
    refine Finset.sum_le_sum (fun n _ ↦ Finset.sum_le_sum (fun e _ ↦ ?_))
    exact Finset.prod_le_prod₀
      (fun m _ ↦ riemannianFiberNormSq_nonneg
        (I := I) (M := M) q 0 (2 + e m) x _)
      (fun m _ ↦ by simpa only [q, P] using hsdata.2.2 (e m) x)
  exact hlocal.trans (mul_le_mul_of_nonneg_left hgrid (hC i))

theorem cc_comm_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
                |tensorL2Inner (I := I) (M := M) (g_fam (T : ℝ)) 0 0
                    (oneMinusConnLapSmoothIter (I := I) (g_fam (T : ℝ)) 0 0 n U).toFun
                    (operatorFieldApply (I := I) (M := M) (g_fam (T : ℝ)) 2 0
                      (scalarTraceCoeff (I := I) (g_fam (T : ℝ))
                        (g_fam ((T : ℝ) - s)))
                      (iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 2 U)).toFun +
                  tensorL2Inner (I := I) (M := M) (g_fam (T : ℝ)) 0 (1 + n)
                    (iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 1 n
                      (covGrad (I := I) (M := M) (g_fam (T : ℝ)) 0 0 U)).toFun
                    (ccOperatorFieldComp (I := I) (M := M)
                      (g_fam (T : ℝ)) 0 (1 + n) (1 + n)
                      (slotExtendIter (I := I) (M := M) (g_fam (T : ℝ)) 1 1 n
                        (scalarFluxCoeff (I := I) (g_fam (T : ℝ))
                          (g_fam ((T : ℝ) - s))))
                      (iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 1 n
                        (covGrad (I := I) (M := M) (g_fam (T : ℝ)) 0 0 U))).toFun| ≤
                  C * ((∑ j ∈ Finset.range (n + 1),
                      ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖) *
                    (∑ j ∈ Finset.range (n + 2),
                      ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖)) := by
  classical
  obtain ⟨ρ, hρ, hρone, hflux⟩ := scalarFlux_span (I := I) (M := M) g_fam hG hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨B, hB_nn, hB⟩ := hflux T hT h hh hhρ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let A : Set ℝ := Set.Icc (0 : ℝ) h
  let C₀ : ℝ → SmoothCcTensor q 1 1 := fun s ↦
    scalarFluxCoeff (I := I) q (g_fam ((T : ℝ) - s))
  let Φ : ℝ → SmoothCcTensor q 1 0 := fun s ↦
    ccOperatorFieldComp (I := I) (M := M) q 1 2 0
      (cometricDoubleTraceField (I := I) q 0)
      (covGrad (I := I) (M := M) q 1 1 (C₀ s))
  have hC₀ : ∀ i s, s ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (1 + i) x
        ((iteratedCovGrad (I := I) q 1 1 i (C₀ s)).toSection x) ≤ B i := by
    intro i s hs x
    simpa only [q, A, C₀] using hB s hs i x
  obtain ⟨D₀, hD₀_nn, hD₀⟩ :=
    fluxDiv_jet_bdd (I := I) (M := M) q C₀ A B hB_nn hC₀
  have hΦ : ∀ i s, s ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (0 + i) x
        ((iteratedCovGrad (I := I) q 1 0 i (Φ s)).toSection x) ≤ D₀ i := by
    simpa only [Φ] using hD₀
  obtain ⟨CG, hCG_nn, hCG⟩ :=
    app_jet_of_bdd (I := I) (M := M) q 1 0 Φ A D₀ hD₀_nn hΦ
  intro n
  obtain ⟨Ct, hCt_nn, hCt⟩ :=
    slot_iterL_uniform (I := I) (M := M) q 0 n C₀ A B hB_nn hC₀
  obtain ⟨Cd, hCd_nn, hCd⟩ :=
    iterL_pair_jet_of (I := I) (M := M) q 0 n Φ A CG hCG_nn hCG
  refine ⟨Ct + Cd, add_nonneg hCt_nn hCd_nn, ?_⟩
  intro s hs U
  let P : ℝ := tensorL2Inner (I := I) (M := M) q 0 0
    (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
    (operatorFieldApply (I := I) (M := M) q 2 0
      (scalarTraceCoeff (I := I) q (g_fam ((T : ℝ) - s)))
      (iteratedCovGrad (I := I) q 0 0 2 U)).toFun
  let G₀ : ℝ := tensorL2Inner (I := I) (M := M) q 0 1
    (covGrad (I := I) (M := M) q 0 0
      (oneMinusConnLapSmoothIter (I := I) q 0 0 n U)).toFun
    (operatorFieldApply (I := I) (M := M) q 1 1 (C₀ s)
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
  let Htop : ℝ := tensorL2Inner (I := I) (M := M) q 0 (1 + n)
    (iteratedCovGrad (I := I) q 0 1 n
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
    (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
      (slotExtendIter (I := I) (M := M) q 1 1 n (C₀ s))
      (iteratedCovGrad (I := I) q 0 1 n
        (covGrad (I := I) (M := M) q 0 0 U))).toFun
  let R : ℝ := tensorL2Inner (I := I) (M := M) q 0 0
    (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
    (operatorFieldApply (I := I) (M := M) q 1 0 (Φ s)
      (covGrad (I := I) (M := M) q 0 0 U)).toFun
  let J : ℝ := (∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
    (∑ j ∈ Finset.range (n + 2),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖)
  have htrans : |G₀ - Htop| ≤ Ct * J := by
    with_unfolding_all
      exact hCt s hs U
  have hder : |R| ≤ Cd * J := by
    simpa only [R, J] using hCd s hs U
  have hgrad : iteratedCovGrad (I := I) q 0 0 1 U =
      covGrad (I := I) (M := M) q 0 0 U := rfl
  have hsplit : P = -G₀ - R := by
    simpa only [P, G₀, R, C₀, Φ, hgrad,
      scalarFlux_eq_slot (I := I) (M := M)] using
      cc_pair_split (I := I) (M := M) q (g_fam ((T : ℝ) - s))
        (oneMinusConnLapSmoothIter (I := I) q 0 0 n U) U
  have hid : P + Htop = -(G₀ - Htop) - R := by
    linarith
  change |P + Htop| ≤ (Ct + Cd) * J
  rw [hid]
  calc
    |-(G₀ - Htop) - R| = |-(G₀ - Htop) + -R| := by rw [sub_eq_add_neg]
    _ ≤ |-(G₀ - Htop)| + |-R| := abs_add_le _ _
    _ = |G₀ - Htop| + |R| := by rw [abs_neg, abs_neg]
    _ ≤ Ct * J + Cd * J := add_le_add htrans hder
    _ = (Ct + Cd) * J := by ring

theorem cc_conn_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          (∀ s ∈ Set.Icc (0 : ℝ) h, (T : ℝ) - s ∈ D.regular) ∧
          ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
                |tensorL2Inner (I := I) (M := M) (g_fam (T : ℝ)) 0 0
                    (oneMinusConnLapSmoothIter (I := I) (g_fam (T : ℝ)) 0 0 n U).toFun
                    (operatorFieldApply (I := I) (M := M) (g_fam (T : ℝ)) 1 0
                      (connTraceCoeff (I := I) (g_fam (T : ℝ))
                        (g_fam ((T : ℝ) - s)))
                      (iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 1 U)).toFun| ≤
                  C * ((∑ j ∈ Finset.range (n + 1),
                      ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖) *
                    (∑ j ∈ Finset.range (n + 2),
                      ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖)) := by
  classical
  refine ⟨1, one_pos, le_rfl, ?_⟩
  intro T hT h hh _ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let K : Set ℝ := Set.Icc ((T : ℝ) - h) (T : ℝ)
  let A : Set ℝ := Set.Icc (0 : ℝ) h
  let Q : ℝ → SmoothCcTensor q 1 0 := fun t ↦
    connTraceCoeff (I := I) q (g_fam t)
  let Φ : ℝ → SmoothCcTensor q 1 0 := fun s ↦ Q ((T : ℝ) - s)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKreg : K ⊆ D.regular := by
    intro t ht
    apply hab
    dsimp only [K] at ht
    exact ⟨hleft.trans ht.1, ht.2.trans hT.2⟩
  have hQjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 1 0 ℝ E)) ∞
      (fun p : M × ℝ ↦ TotalSpace.mk' (TensorRSModel 1 0 ℝ E)
        (E := fun z : M ↦ TensorRSSpace 1 0 I z) p.1
        ((Q p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    simpa only [Q, q] using connTrace_joint (I := I) (M := M) g_fam hG q
  obtain ⟨B, hB_nn, hQ⟩ := joint_jet_bdd (I := I) (M := M) q 1 0 Q
    hK hKreg hQjoint
  have hreg : ∀ s ∈ A, (T : ℝ) - s ∈ D.regular := by
    intro s hs
    apply hKreg
    constructor <;> dsimp only [K, A] at hs ⊢ <;> linarith [hs.1, hs.2]
  have hΦ : ∀ i s, s ∈ A → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) q 1 (0 + i) x
        ((iteratedCovGrad (I := I) q 1 0 i (Φ s)).toSection x) ≤ B i := by
    intro i s hs x
    have htK : (T : ℝ) - s ∈ K := by
      constructor <;> dsimp only [K, A] at hs ⊢ <;> linarith [hs.1, hs.2]
    simpa only [Φ] using hQ i ((T : ℝ) - s) htK x
  obtain ⟨CG, hCG_nn, hCG⟩ :=
    app_jet_of_bdd (I := I) (M := M) q 1 0 Φ A B hB_nn hΦ
  refine ⟨?_, fun n ↦ ?_⟩
  · intro s hs
    exact hreg s hs
  · obtain ⟨C, hC_nn, hC⟩ :=
      iterL_pair_jet_of (I := I) (M := M) q 0 n Φ A CG hCG_nn hCG
    refine ⟨C, hC_nn, ?_⟩
    intro s hs U
    with_unfolding_all
      exact hC s hs U

theorem cc_lap_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          (∀ s ∈ Set.Icc (0 : ℝ) h, (T : ℝ) - s ∈ D.regular) ∧
          ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
                tensorL2Inner (I := I) (M := M) (g_fam (T : ℝ)) 0 0
                    (oneMinusConnLapSmoothIter (I := I) (g_fam (T : ℝ)) 0 0 n U).toFun
                    (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                      (g_fam ((T : ℝ) - s)) U).toFun ≤
                  ((1 : ℝ) / 3) *
                      ‖SmoothCcTensor.toL2
                        (castCcTensorRank (I := I) (M := M) (g_fam (T : ℝ)) 0
                          (by omega : 0 + (n + 1) = 1 + n)
                          (iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 (n + 1) U))‖ ^ 2 +
                    C * ((∑ j ∈ Finset.range (n + 1),
                        ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖) *
                      (∑ j ∈ Finset.range (n + 2),
                        ‖iteratedCovGrad (I := I) (g_fam (T : ℝ)) 0 0 j U‖)) := by
  classical
  obtain ⟨ρp, hρp, hρp_one, hp⟩ := cc_comm_span (I := I) (M := M) g_fam hG hab
  obtain ⟨ρc, hρc, _, hc⟩ := cc_conn_span (I := I) (M := M) g_fam hG hab
  obtain ⟨ρm, hρm, _, hm⟩ := metricDifference_span (I := I) (M := M) g_fam hG hab
  let ρ : ℝ := min ρp (min ρc ρm)
  have hρ : 0 < ρ := lt_min hρp (lt_min hρc hρm)
  have hρ_one : ρ ≤ 1 := (min_le_left ρp (min ρc ρm)).trans hρp_one
  have hρp_le : ρ ≤ ρp := min_le_left _ _
  have hρc_le : ρ ≤ ρc :=
    (min_le_right ρp (min ρc ρm)).trans (min_le_left ρc ρm)
  have hρm_le : ρ ≤ ρm :=
    (min_le_right ρp (min ρc ρm)).trans (min_le_right ρc ρm)
  refine ⟨ρ, hρ, hρ_one, ?_⟩
  intro T hT h hh hhρ hleft
  have hp' := hp T hT h hh (hhρ.trans hρp_le) hleft
  obtain ⟨hreg, hc'⟩ := hc T hT h hh (hhρ.trans hρc_le) hleft
  obtain ⟨Jm, hJm, hm'⟩ := hm T hT h hh (hhρ.trans hρm_le) hleft
  refine ⟨hreg, fun n ↦ ?_⟩
  obtain ⟨Cp, hCp_nn, hCp⟩ := hp' n
  obtain ⟨Cc, hCc_nn, hCc⟩ := hc' n
  refine ⟨Cp + Cc, add_nonneg hCp_nn hCc_nn, ?_⟩
  intro s hs U
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let g : SmoothRiemannianMetric I M := g_fam ((T : ℝ) - s)
  let K : SmoothCcTensor q 0 2 :=
    metricDifferenceCcTensor (I := I) (M := M) q g
  let k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    ccTensorBilinSymm (I := I) q K
  have htie : ∀ y v w, g.inner y v w = q.inner y v w + k y v w := by
    intro y v w
    simp only [k, K]
    rw [metricDifference_bilin (I := I) (M := M)]
    ring
  have hsmall : metricCauchySchwarzBound (I := I) q k (1 / 4 : ℝ) := by
    simpa only [q, g, K, k] using (hm' s hs).2.1
  let X : SmoothCcTensor q 0 0 :=
    oneMinusConnLapSmoothIter (I := I) q 0 0 n U
  let A : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 2 0 (scalarTraceCoeff (I := I) q g)
      (iteratedCovGrad (I := I) q 0 0 2 U)
  let B : SmoothCcTensor q 0 0 :=
    operatorFieldApply (I := I) (M := M) q 1 0 (connTraceCoeff (I := I) q g)
      (iteratedCovGrad (I := I) q 0 0 1 U)
  let Atop : SmoothCcTensor q 0 (1 + n) :=
    castCcTensorRank (I := I) (M := M) q 0
      (by omega : 0 + (n + 1) = 1 + n)
      (iteratedCovGrad (I := I) q 0 0 (n + 1) U)
  let P : ℝ := tensorL2Inner (I := I) (M := M) q 0 0 X.toFun A.toFun
  let Q : ℝ := tensorL2Inner (I := I) (M := M) q 0 0 X.toFun B.toFun
  let Htop : ℝ := tensorL2Inner (I := I) (M := M) q 0 (1 + n) Atop.toFun
    (ccOperatorFieldComp (I := I) (M := M) q 0 (1 + n) (1 + n)
      (slotExtendIter (I := I) (M := M) q 1 1 n
        (scalarFluxCoeff (I := I) q g)) Atop).toFun
  let Dtop : ℝ := ((1 : ℝ) / 3) * ‖SmoothCcTensor.toL2 Atop‖ ^ 2
  let J : ℝ := (∑ j ∈ Finset.range (n + 1),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
    (∑ j ∈ Finset.range (n + 2),
      ‖iteratedCovGrad (I := I) q 0 0 j U‖)
  have hfront :
      iteratedCovGrad (I := I) q 0 1 n
          (covGrad (I := I) (M := M) q 0 0 U) = Atop := by
    dsimp only [Atop]
    apply eq_of_heq
    exact HEq.trans
      (iteratedCovGrad_covGrad_comm_heq (I := I) (M := M) q 0 0 n U)
      (castCcTensorRank_heq (I := I) (M := M) q 0
        (by omega : 0 + (n + 1) = 1 + n)
        (iteratedCovGrad (I := I) q 0 0 (n + 1) U)).symm
  have hcomm : |P + Htop| ≤ Cp * J := by
    have hcomm' := hCp s hs U
    rw [hfront] at hcomm'
    simpa only [q, g, X, A, P, Htop, J] using hcomm'
  have hlast : -Htop ≤ Dtop := by
    have hlast' := cc_last_pair (I := I) (M := M) q g k htie
      (by norm_num : (1 / 4 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      hsmall n U
    rw [show ((1 / 4 : ℝ) / (1 - 1 / 4)) = 1 / 3 by norm_num] at hlast'
    simpa only [Htop, Atop, Dtop, scalarFlux_eq_slot (I := I) (M := M)] using hlast'
  have hprincipal : P ≤ Dtop + Cp * J := by
    have hsum : P + Htop ≤ Cp * J :=
      le_trans (le_abs_self (P + Htop)) hcomm
    linarith
  have hconnection : -Q ≤ Cc * J := by
    exact le_trans (neg_le_abs Q)
      (by simpa only [q, g, X, B, Q, J] using hCc s hs U)
  have hsplit :
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun
          (scalarLapDiffCc (I := I) q g U).toFun = P - Q := by
    rw [scalarLapDiffCc]
    calc
      tensorL2Inner (I := I) (M := M) q 0 0 X.toFun (A - B).toFun =
          (⟪X, A - B⟫_ℝ : ℝ) :=
        (SmoothCcTensor.inner_def (I := I) (M := M) X (A - B)).symm
      _ = (⟪X, A⟫_ℝ : ℝ) - (⟪X, B⟫_ℝ : ℝ) := by rw [inner_sub_right]
      _ = P - Q := by
        rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rw [show
    tensorL2Inner (I := I) (M := M) q 0 0
        (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
        (scalarLapDiffCc (I := I) q g U).toFun = P - Q by
      simpa only [X] using hsplit]
  change P - Q ≤ Dtop + (Cp + Cc) * J
  rw [sub_eq_add_neg]
  calc
    P + -Q ≤ (Dtop + Cp * J) + Cc * J := add_le_add hprincipal hconnection
    _ = Dtop + (Cp + Cc) * J := by ring

theorem cc_a2_span
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : ℝ} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : ℝ) ∈ Set.Icc a b →
        ∀ h : ℝ, 0 < h → h ≤ ρ → a ≤ (T : ℝ) - h →
          (∀ s ∈ Set.Icc (0 : ℝ) h, (T : ℝ) - s ∈ D.regular) ∧
          ∀ n : ℕ, ∃ Cmid : ℝ, 0 ≤ Cmid ∧
            ∀ s ∈ Set.Icc (0 : ℝ) h,
              ∀ (F : Finset
                  (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
                    (I := I) (M := M) (g_fam (T : ℝ)) 0 0))
                (v : TensorHs (I := I) (M := M) (g_fam (T : ℝ)) 0 0 0)
                (hv : (Function.support v.coeff).Finite),
                hv.toFinset ⊆ F →
                  2 * ∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                        (v.coeff i *
                          tensorL2Coeff (I := I) (M := M)
                            (tensorResolventL2_isCompactOperator
                              (I := I) (M := M) (g_fam (T : ℝ)) 0 0)
                            (SmoothCcTensor.toL2
                              (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                                (g_fam ((T : ℝ) - s))
                                (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                    ((5 : ℝ) / 3) *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i
                            ((n + 1 : ℕ) : ℝ) * (v.coeff i) ^ 2) +
                      Cmid *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
                            (v.coeff i) ^ 2) := by
  classical
  obtain ⟨ρ, hρ, hρone, hlap⟩ := cc_lap_span (I := I) (M := M) g_fam hG hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨hreg, hlap'⟩ := hlap T hT h hh hhρ hleft
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let gm : ℝ → SmoothRiemannianMetric I M := fun s ↦ g_fam ((T : ℝ) - s)
  let A : Set ℝ := Set.Icc (0 : ℝ) h
  refine ⟨hreg, fun n ↦ ?_⟩
  obtain ⟨Clap, hClap_nn, hClap⟩ := hlap' n
  have hlap'' : ∀ s, s ∈ A → ∀ U : SmoothCcTensor q 0 0,
      tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (scalarLapDiffCc (I := I) q (gm s) U).toFun ≤
        ((1 : ℝ) / 3) *
            ‖SmoothCcTensor.toL2
              (castCcTensorRank (I := I) (M := M) q 0
                (by omega : 0 + (n + 1) = 1 + n)
                (iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2 +
          Clap * ((∑ j ∈ Finset.range (n + 1),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖iteratedCovGrad (I := I) q 0 0 j U‖)) := by
    intro s hs U
    simpa only [q, gm, A] using hClap s hs U
  obtain ⟨Cmid, hCmid_nn, hcore⟩ :=
    finite_lap_uniform (I := I) (M := M) q gm A n Clap hClap_nn hlap''
  refine ⟨Cmid, hCmid_nn, ?_⟩
  intro s hs F v hv hsub
  have hcoeff : ∀ i, i ∉ hv.toFinset → v.coeff i = 0 := by
    intro i hi
    by_contra hne
    exact hi (hv.mem_toFinset.mpr (Function.mem_support.mpr hne))
  have hlhs :
      (∑ i ∈ hv.toFinset,
          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (v.coeff i *
              tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2
                  (scalarLapDiffCc (I := I) q (gm s)
                    (tensorHsSmoothRepr (I := I) (M := M) v hv))) i)) =
        ∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (v.coeff i *
              tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
                (SmoothCcTensor.toL2
                  (scalarLapDiffCc (I := I) q (gm s)
                    (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) := by
    apply Finset.sum_subset hsub
    intro i hi hiF
    rw [hcoeff i hiF, zero_mul, mul_zero]
  have hhi :
      (∑ i ∈ hv.toFinset,
          tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (v.coeff i) ^ 2) =
        ∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : ℝ) *
            (v.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i hi hiF
    norm_num [hcoeff i hiF]
  have hlo :
      (∑ i ∈ hv.toFinset,
          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (v.coeff i) ^ 2) =
        ∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i (n : ℝ) *
            (v.coeff i) ^ 2 := by
    apply Finset.sum_subset hsub
    intro i hi hiF
    norm_num [hcoeff i hiF]
  have hmain := hcore s (by simpa only [A] using hs) v hv
  rw [hlhs, hhi, hlo] at hmain
  simpa only [q, gm, A] using hmain

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/Garding/Scalar/Nonautonomous/FiniteSpan.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/LowerBound.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open MeasureTheory Set

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff ENNReal

private local instance instMeasurableSpaceM
    {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance instBorelSpaceM
    {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

theorem w_fixed_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 3)
    (tauMax : Real) :
    ∃ B : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {v : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ v ->
        (∀ x : M, 0 < v x) ->
        (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ->
        B ≤
          wFunctional (riemannianVolumeMeasure I M g) 3 tau
            (fun x => metricScalarAt (I := I) (M := M) g x)
            (fun x =>
              g.inner x
                (gradientFun (I := I) g
                  (perelmanPotential 3 tau (fun y => v y * v y)) x)
                (gradientFun (I := I) g
                  (perelmanPotential 3 tau (fun y => v y * v y)) x))
            (perelmanPotential 3 tau (fun y => v y * v y)) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let R : M -> Real := fun x => metricScalarAt (I := I) (M := M) g x
  have hRcont : Continuous R := by
    simpa only [R] using (metricScalar_smooth (I := I) (M := M) g).continuous
  obtain ⟨K, hK⟩ := (isCompact_range hRcont.abs).bddAbove
  let K0 := max 0 K
  have hK0 : 0 ≤ K0 := le_max_left 0 K
  have hRlower (x : M) : -K0 ≤ R x := by
    have habs : |R x| ≤ K := hK ⟨x, rfl⟩
    have habs0 : |R x| ≤ K0 := habs.trans (le_max_right 0 K)
    exact (abs_le.mp habs0).1
  obtain ⟨L, hLog⟩ := logSobolev_closed (I := I) (M := M) g hdim tauMax
  refine ⟨-tauMax * K0 - L - ((3 : Real) / 2) *
      Real.log (4 * Real.pi) - 3, ?_⟩
  intro tau htau v hv hpos hmass
  have htau0 : 0 < tau := htau.1
  have htau_le : tau ≤ tauMax := htau.2
  have hmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [μ] using hmass
  let energy : M -> Real := fun x =>
    g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x)
  let entropy : M -> Real := fun x => v x ^ 2 * Real.log (v x ^ 2)
  let A : Real := ∫ x, energy x ∂μ
  let S : Real := ∫ x, R x * v x ^ 2 ∂μ
  let Ent : Real := ∫ x, entropy x ∂μ
  have henergy0 (x : M) : 0 ≤ energy x := by
    by_cases hzero : gradFun (I := I) g v x = 0
    · change 0 ≤ g.inner x
        (gradFun (I := I) g v x) (gradFun (I := I) g v x)
      rw [hzero]
      simpa only [map_zero] using (le_refl (0 : Real))
    · exact (g.pos x (gradFun (I := I) g v x) hzero).le
  have hA0 : 0 ≤ A := integral_nonneg henergy0
  have henergy_cont : Continuous energy := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨_, hv⟩) (gradG (I := I) g ⟨_, hv⟩)
    exact hinner.congr (fun _ => rfl)
  have hv2cont : Continuous (fun x => v x ^ 2) := hv.continuous.pow 2
  have hR2cont : Continuous (fun x => R x * v x ^ 2) := hRcont.mul hv2cont
  have hentcont : Continuous entropy := by
    have hlogv2 : Continuous (fun x => Real.log (v x ^ 2)) :=
      hv2cont.log fun x => pow_ne_zero 2 (hpos x).ne'
    exact hv2cont.mul hlogv2
  have henergy_int : Integrable energy μ :=
    henergy_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv2int : Integrable (fun x => v x ^ 2) μ :=
    hv2cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR2int : Integrable (fun x => R x * v x ^ 2) μ :=
    hR2cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hentint : Integrable entropy μ :=
    hentcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS0 : -K0 ≤ S := by
    have hnegint : Integrable (fun x => (-K0) * v x ^ 2) μ := hv2int.const_mul _
    have hmono :
        (∫ x, (-K0) * v x ^ 2 ∂μ) ≤ ∫ x, R x * v x ^ 2 ∂μ := by
      exact integral_mono hnegint hR2int fun x =>
        mul_le_mul_of_nonneg_right (hRlower x) (sq_nonneg (v x))
    change -K0 ≤ ∫ x, R x * v x ^ 2 ∂μ
    calc
      -K0 = ∫ x, (-K0) * v x ^ 2 ∂μ := by
        rw [integral_const_mul, hmass']
        ring
      _ ≤ ∫ x, R x * v x ^ 2 ∂μ := hmono
  have hscaledS : -tauMax * K0 ≤ tau * S := by
    calc
      -tauMax * K0 ≤ -tau * K0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr htau_le) hK0]
      _ ≤ tau * S := by
        simpa only [mul_neg, mul_one, neg_mul] using
          mul_le_mul_of_nonneg_left hS0 htau0.le
  have hLog' := hLog htau hv hpos hmass
  change Ent ≤ 2 * tau * A - ((3 : Real) / 2) * Real.log tau + L at hLog'
  have hW :
      wFunctional μ 3 tau R
          (fun x =>
            g.inner x
              (gradientFun (I := I) g
                (perelmanPotential 3 tau (fun y => v y * v y)) x)
              (gradientFun (I := I) g
                (perelmanPotential 3 tau (fun y => v y * v y)) x))
          (perelmanPotential 3 tau (fun y => v y * v y)) =
        4 * tau * A + tau * S - Ent +
          (Real.log (perelmanDensityPrefactor 3 tau) - 3) := by
    rw [w_square_form μ g 3 htau0 R hv hpos]
    calc
      (∫ x,
          4 * tau * g.inner x
              (gradientFun (I := I) g v x)
              (gradientFun (I := I) g v x) +
            tau * R x * (v x * v x) -
            (v x * v x) * Real.log (v x * v x) +
            (Real.log (perelmanDensityPrefactor 3 tau) - (3 : Real)) *
              (v x * v x) ∂μ) =
          ∫ x,
            (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x +
              (Real.log (perelmanDensityPrefactor 3 tau) - 3) * v x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [energy, entropy, gradient_eq_gradFun, pow_two]
        ring
      _ = 4 * tau * A + tau * S - Ent +
          (Real.log (perelmanDensityPrefactor 3 tau) - 3) := by
        let c := Real.log (perelmanDensityPrefactor 3 tau) - 3
        have hdir : Integrable (fun x => (4 * tau) * energy x) μ :=
          henergy_int.const_mul _
        have hscal : Integrable (fun x => tau * (R x * v x ^ 2)) μ :=
          hR2int.const_mul _
        have hnorm : Integrable (fun x => c * v x ^ 2) μ :=
          hv2int.const_mul _
        calc
          (∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x +
              c * v x ^ 2 ∂μ) =
              (∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) - entropy x ∂μ) +
                ∫ x, c * v x ^ 2 ∂μ := by
            exact integral_add ((hdir.add hscal).sub hentint) hnorm
          _ = ((∫ x, (4 * tau) * energy x + tau * (R x * v x ^ 2) ∂μ) -
                ∫ x, entropy x ∂μ) + ∫ x, c * v x ^ 2 ∂μ := by
            congr 1
            simpa only [Pi.add_apply] using
              (integral_sub (hdir.add hscal) hentint)
          _ = (((∫ x, (4 * tau) * energy x ∂μ) +
                  ∫ x, tau * (R x * v x ^ 2) ∂μ) -
                ∫ x, entropy x ∂μ) + ∫ x, c * v x ^ 2 ∂μ := by
            rw [integral_add hdir hscal]
          _ = 4 * tau * A + tau * S - Ent +
              (Real.log (perelmanDensityPrefactor 3 tau) - 3) := by
            dsimp only [A, S, Ent, c]
            rw [integral_const_mul, integral_const_mul, integral_const_mul, hmass']
            ring
  have hpref := log_prefactor 3 htau0
  have hbase : (4 * Real.pi : Real) ≠ 0 :=
    (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [show 4 * Real.pi * tau = (4 * Real.pi) * tau by ring,
    Real.log_mul hbase htau0.ne'] at hpref
  norm_num at hpref
  change -tauMax * K0 - L - ((3 : Real) / 2) * Real.log (4 * Real.pi) - 3 ≤
    wFunctional μ 3 tau R
      (fun x =>
        g.inner x
          (gradientFun (I := I) g
            (perelmanPotential 3 tau (fun y => v y * v y)) x)
          (gradientFun (I := I) g
            (perelmanPotential 3 tau (fun y => v y * v y)) x))
      (perelmanPotential 3 tau (fun y => v y * v y))
  rw [hW, hpref]
  nlinarith [mul_nonneg htau0.le hA0]

theorem w_density_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 3)
    (tauMax : Real) :
    ∃ B : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {u : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ u ->
        (∀ x : M, 0 < u x) ->
        (∫ x, u x ∂(riemannianVolumeMeasure I M g)) = 1 ->
        B ≤
          wFunctional (riemannianVolumeMeasure I M g) 3 tau
            (fun x => metricScalarAt (I := I) (M := M) g x)
            (fun x =>
              g.inner x
                (gradientFun (I := I) g (perelmanPotential 3 tau u) x)
                (gradientFun (I := I) g (perelmanPotential 3 tau u) x))
            (perelmanPotential 3 tau u) := by
  obtain ⟨B, hB⟩ := w_fixed_lower (I := I) (M := M) g hdim tauMax
  refine ⟨B, ?_⟩
  intro tau htau u hu hpos hmass
  let v : M -> Real := fun x => Real.sqrt (u x)
  have hv : ContMDiff I 𝓘(Real, Real) ∞ v := by
    intro x
    have hsqrt : ContMDiffAt 𝓘(Real, Real) 𝓘(Real, Real) ∞ Real.sqrt (u x) :=
      (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt
    exact hsqrt.comp x (hu x)
  have hvpos (x : M) : 0 < v x := Real.sqrt_pos.2 (hpos x)
  have hv_sq (x : M) : v x * v x = u x := by
    change Real.sqrt (u x) * Real.sqrt (u x) = u x
    exact Real.mul_self_sqrt (hpos x).le
  have hmassv :
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 := by
    calc
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) =
          ∫ x, u x ∂(riemannianVolumeMeasure I M g) := by
        apply integral_congr_ae
        filter_upwards with x
        simpa only [pow_two] using hv_sq x
      _ = 1 := hmass
  have hbound := hB htau hv hvpos hmassv
  have huv : (fun x => v x * v x) = u := funext hv_sq
  simpa only [huv] using hbound

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/LowerBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/WeightedHessian.lean ======
section



open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Filter MeasureTheory DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [IsManifold I 1 M]
variable [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [IsManifold I 1 M] [T2Space M] in
private theorem grad_g_mk_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : M → Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    gradG (I := I) g
        (⟨f, hf⟩ : C^∞⟮I, M; Real⟯) x =
      gradientFun (I := I) g f x := by
  change gradFun (I := I) g f x = gradientFun (I := I) g f x
  exact (gradient_eq_gradFun (I := I) g f x).symm

omit [IsManifold I 1 M] in
private theorem weighted_int [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f q : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (hq : Continuous q) :
    Integrable q
      (expNegPotentialWeightedMeasure
        (riemannianVolumeMeasure (I := I) (M := M) g) f) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hFiniteMeasure : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let _ := hFiniteMeasure
  have hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity f x)) μ :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hf).continuous).aemeasurable
  have hfinite :
      ∀ᵐ x ∂μ, ENNReal.ofReal (expNegPotentialDensity f x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [expNegPotentialWeightedMeasure]
  apply (integrable_withDensity_iff_integrable_smul₀' hmeas hfinite).2
  have hbase : Integrable
      (fun x : M => expNegPotentialDensity f x * q x) μ := by
    exact ((expNegPotentialDensity_contMDiff (I := I) hf).continuous.mul hq)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [expNegPotentialDensity,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using hbase

private theorem int7_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f0 f1 f2 f3 f4 f5 f6 : X -> Real}
    (h0I : Integrable f0 μ) (h1I : Integrable f1 μ)
    (h2I : Integrable f2 μ) (h3I : Integrable f3 μ)
    (h4I : Integrable f4 μ) (h5I : Integrable f5 μ)
    (h6I : Integrable f6 μ)
    (h0 : (∫ x, f0 x ∂μ) = 0) (h1 : (∫ x, f1 x ∂μ) = 0)
    (h2 : (∫ x, f2 x ∂μ) = 0) (h3 : (∫ x, f3 x ∂μ) = 0)
    (h4 : (∫ x, f4 x ∂μ) = 0) (h5 : (∫ x, f5 x ∂μ) = 0)
    (h6 : (∫ x, f6 x ∂μ) = 0)
    (c0 c1 c2 c3 c4 c5 c6 : Real) :
    (∫ x,
        ((((((c0 * f0 x + c1 * f1 x) + c2 * f2 x) + c3 * f3 x) +
          c4 * f4 x) + c5 * f5 x) + c6 * f6 x)
      ∂μ) = 0 := by
  let g0 : X -> Real := fun x => c0 * f0 x
  let g1 : X -> Real := fun x => c1 * f1 x
  let g2 : X -> Real := fun x => c2 * f2 x
  let g3 : X -> Real := fun x => c3 * f3 x
  let g4 : X -> Real := fun x => c4 * f4 x
  let g5 : X -> Real := fun x => c5 * f5 x
  let g6 : X -> Real := fun x => c6 * f6 x
  have hc0I : Integrable g0 μ := by simpa only [g0] using h0I.const_mul c0
  have hc1I : Integrable g1 μ := by simpa only [g1] using h1I.const_mul c1
  have hc2I : Integrable g2 μ := by simpa only [g2] using h2I.const_mul c2
  have hc3I : Integrable g3 μ := by simpa only [g3] using h3I.const_mul c3
  have hc4I : Integrable g4 μ := by simpa only [g4] using h4I.const_mul c4
  have hc5I : Integrable g5 μ := by simpa only [g5] using h5I.const_mul c5
  have hc6I : Integrable g6 μ := by simpa only [g6] using h6I.const_mul c6
  have hg0 : (∫ x, g0 x ∂μ) = 0 := by
    dsimp only [g0]
    rw [integral_const_mul, h0]
    ring
  have hg1 : (∫ x, g1 x ∂μ) = 0 := by
    dsimp only [g1]
    rw [integral_const_mul, h1]
    ring
  have hg2 : (∫ x, g2 x ∂μ) = 0 := by
    dsimp only [g2]
    rw [integral_const_mul, h2]
    ring
  have hg3 : (∫ x, g3 x ∂μ) = 0 := by
    dsimp only [g3]
    rw [integral_const_mul, h3]
    ring
  have hg4 : (∫ x, g4 x ∂μ) = 0 := by
    dsimp only [g4]
    rw [integral_const_mul, h4]
    ring
  have hg5 : (∫ x, g5 x ∂μ) = 0 := by
    dsimp only [g5]
    rw [integral_const_mul, h5]
    ring
  have hg6 : (∫ x, g6 x ∂μ) = 0 := by
    dsimp only [g6]
    rw [integral_const_mul, h6]
    ring
  have hadd0 (u v : X -> Real) (huI : Integrable u μ) (hvI : Integrable v μ)
      (hu : (∫ x, u x ∂μ) = 0) (hv : (∫ x, v x ∂μ) = 0) :
      (∫ x, (u + v) x ∂μ) = 0 := by
    calc
      (∫ x, (u + v) x ∂μ) = (∫ x, u x ∂μ) + ∫ x, v x ∂μ := by
        simpa only [Pi.add_apply] using integral_add huI hvI
      _ = 0 := by rw [hu, hv]; ring
  have hg01 : (∫ x, (g0 + g1) x ∂μ) = 0 := hadd0 g0 g1 hc0I hc1I hg0 hg1
  have hg012 : (∫ x, ((g0 + g1) + g2) x ∂μ) = 0 :=
    hadd0 (g0 + g1) g2 (hc0I.add hc1I) hc2I hg01 hg2
  have hg0123 : (∫ x, (((g0 + g1) + g2) + g3) x ∂μ) = 0 :=
    hadd0 ((g0 + g1) + g2) g3 ((hc0I.add hc1I).add hc2I) hc3I hg012 hg3
  have hg01234 : (∫ x, ((((g0 + g1) + g2) + g3) + g4) x ∂μ) = 0 :=
    hadd0 (((g0 + g1) + g2) + g3) g4
      (((hc0I.add hc1I).add hc2I).add hc3I) hc4I hg0123 hg4
  have hg012345 : (∫ x, (((((g0 + g1) + g2) + g3) + g4) + g5) x ∂μ) = 0 :=
    hadd0 ((((g0 + g1) + g2) + g3) + g4) g5
      ((((hc0I.add hc1I).add hc2I).add hc3I).add hc4I) hc5I hg01234 hg5
  have hall : (∫ x, ((((((g0 + g1) + g2) + g3) + g4) + g5) + g6) x ∂μ) = 0 :=
    hadd0 (((((g0 + g1) + g2) + g3) + g4) + g5) g6
      (((((hc0I.add hc1I).add hc2I).add hc3I).add hc4I).add hc5I) hc6I
      hg012345 hg6
  simpa only [g0, g1, g2, g3, g4, g5, g6, Pi.add_apply] using hall

omit [T2Space M] in
private theorem norm_sq_shift
    (g : SmoothRiemannianMetric I M) {x : M}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 x)
    (a r l : Real)
    (hA : metricTracePair0SAt (I := I) g A = r)
    (hB : metricTracePair0SAt (I := I) g B = l) :
    normSq0S (I := I) g x 2
        (A + B - a • metricTensor0S (I := I) g x) =
      normSq0S (I := I) g x 2 A +
        normSq0S (I := I) g x 2 B +
        2 * inner02 (I := I) g x A B -
        2 * a * (r + l) + a ^ 2 * (Module.finrank Real E : Real) := by
  classical
  let D := tensor0SMetricData (I := I) g x 2
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h' i j
  have hmetric :
      normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) =
        (Module.finrank Real E : Real) := by
    change normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) =
      (Module.finrank Real (TangentSpace I x) : Real)
    simpa only [Fintype.card_fin] using
      normSq0S_metricTensor0S_eq_card (I := I) g basis
      (identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) hinv
  have hBA : inner0S (I := I) g x 2 B A = inner02 (I := I) g x A B := by
    rw [inner0S_symm (I := I) g x B A]
    rfl
  have hAg :
      inner0S (I := I) g x 2 A (metricTensor0S (I := I) g x) = r := by
    rw [inner0S_symm (I := I) g x A (metricTensor0S (I := I) g x)]
    exact hA
  have hBackground :
      inner0S (I := I) g x 2 B (metricTensor0S (I := I) g x) = l := by
    rw [inner0S_symm (I := I) g x B (metricTensor0S (I := I) g x)]
    exact hB
  rw [normSq0S_eq_inner]
  change D.inner
      (A + B - a • metricTensor0S (I := I) g x)
      (A + B - a • metricTensor0S (I := I) g x) = _
  unfold MetricFiberData.inner
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  change
    inner0S (I := I) g x 2 A A + inner0S (I := I) g x 2 B A -
          a * inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) A +
        (inner0S (I := I) g x 2 A B + inner0S (I := I) g x 2 B B -
          a * inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) B) -
      a *
        (inner0S (I := I) g x 2 A (metricTensor0S (I := I) g x) +
          inner0S (I := I) g x 2 B (metricTensor0S (I := I) g x) -
          a * inner0S (I := I) g x 2
            (metricTensor0S (I := I) g x) (metricTensor0S (I := I) g x)) = _
  rw [hBA, hAg, hBackground]
  rw [show inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) A = r from hA]
  rw [show inner0S (I := I) g x 2 (metricTensor0S (I := I) g x) B = l from hB]
  rw [show inner0S (I := I) g x 2 A B = inner02 (I := I) g x A B from rfl]
  rw [← normSq0S_eq_inner, ← normSq0S_eq_inner, ← normSq0S_eq_inner, hmetric]
  ring

theorem weighted_hess_split [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ∫ x,
        (inner02 (I := I) g x (metricRicciAt (I := I) (M := M) g x)
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) -
          metricRicciAt (I := I) (M := M) g x
            (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
              (gradG (I := I) g ⟨_, hf⟩ x)) -
          (1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x *
            (ΔG (I := I) g ⟨_, hf⟩ x -
              g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) f) = 0 := by
  have hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity f x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hf).continuous).aemeasurable
  exact weightedDivZero_of_connTrace (I := I) g hf
    (ricDriftVec (I := I) g hf) hmeas
    (fun x => ricDriftDiv (I := I) g hf x)
    (fun x => ricDriftAct (I := I) g hf x)
    (fun x => by ring)

theorem weighted_bochner [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ∫ x,
        (normSq0S (I := I) g x 2
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) +
          metricRicciAt (I := I) (M := M) g x
            (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
              (gradG (I := I) g ⟨_, hf⟩ x)) -
          (ΔG (I := I) g ⟨_, hf⟩ x -
              g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)) ^ 2 -
          (1 / 2 : Real) *
            g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
              (gradG (I := I) g ⟨_, hf⟩ x) *
            (ΔG (I := I) g ⟨_, hf⟩ x -
              g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) f) = 0 := by
  classical
  by_cases hdim : Module.finrank Real E = 0
  · apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun x => by
      have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
      let hSubsingleton : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp htang
      let _ := hSubsingleton
      have hgrad : gradG (I := I) g ⟨_, hf⟩ x = 0 := Subsingleton.elim _ _
      let basis := Module.finBasis Real (TangentSpace I x)
      let gInv : Fin (Module.finrank Real (TangentSpace I x)) ->
          Fin (Module.finrank Real (TangentSpace I x)) -> Real := fun _ _ => 0
      have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      have hunivT :
          (Finset.univ : Finset (Fin (Module.finrank Real (TangentSpace I x)))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      have hHessNorm :
          normSq0S (I := I) g x 2
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) = 0 := by
        rw [normSq0S_two_eq_coord (I := I) g x basis gInv hinv]
        rw [hunivT]
        simp
      have hunivE :
          (Finset.univ : Finset (Fin (Module.finrank Real E))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have hi : i.val < 0 := by simpa only [hdim] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      have hLap : ΔG (I := I) g ⟨_, hf⟩ x = 0 := by
        change divergenceG (I := I) g
          (gradG (I := I) g (⟨f, hf⟩ : C^∞⟮I, M; Real⟯)) x = 0
        rw [divergence_g_def, localDivergence_def, hunivE]
        simp
      have hRic :
          metricRicciAt (I := I) (M := M) g x
              (vec2 (I := I) (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0 := by
        exact (metricRicciAt (I := I) (M := M) g x).map_coord_zero
          (i := 0) (by simp [vec2])
      have hinner :
          g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
        rw [(g.inner x).map_zero, zero_apply]
      change
        normSq0S (I := I) g x 2
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) +
            metricRicciAt (I := I) (M := M) g x
              (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)) -
            (ΔG (I := I) g ⟨_, hf⟩ x -
                g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x)) ^ 2 -
            (1 / 2 : Real) *
              g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x) *
              (ΔG (I := I) g ⟨_, hf⟩ x -
                g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x)) = 0
      rw [hgrad, hHessNorm, hLap, hRic, hinner]
      ring
  · let hNeZero : NeZero (Module.finrank Real E) := ⟨hdim⟩
    let _ := hNeZero
    let q : M -> Real := fun x =>
      g.inner x (gradG (I := I) g ⟨_, hf⟩ x) (gradG (I := I) g ⟨_, hf⟩ x)
    have hq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) q := by
      change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (normGradSqFun (I := I) g f)
      exact normGradSqFun_contMDiff (I := I) g hf
    let L : M -> Real := ΔG (I := I) g ⟨_, hf⟩
    have hL : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) L := by
      simpa only [L] using Δ_g_contMDiff (I := I) g ⟨_, hf⟩
    let z : M -> Real := fun x => L x - q x
    have hz : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) z := by
      exact hL.sub hq
    let cross : M -> Real := fun x =>
      g.inner x (gradG (I := I) g ⟨_, hL⟩ x) (gradG (I := I) g ⟨_, hf⟩ x)
    have hcross : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) cross := by
      simpa only [cross] using
        (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
          (gradG (I := I) g ⟨_, hL⟩) (gradG (I := I) g ⟨_, hf⟩))
    let A0 : M -> Real := fun x =>
      (1 / 2 : Real) * (ΔG (I := I) g ⟨_, hq⟩ x + q x * z x)
    let A1 : M -> Real := fun x => ΔG (I := I) g ⟨_, hL⟩ x - cross x
    let A2 : M -> Real := fun x => ΔG (I := I) g ⟨_, hL⟩ x + L x * z x
    have hA0 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) A0 := by
      exact contMDiff_const.mul
        ((Δ_g_contMDiff (I := I) g ⟨_, hq⟩).add (hq.mul hz))
    have hA1 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) A1 := by
      exact (Δ_g_contMDiff (I := I) g ⟨_, hL⟩).sub hcross
    have hA2 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) A2 := by
      exact (Δ_g_contMDiff (I := I) g ⟨_, hL⟩).add (hL.mul hz)
    let μw := expNegPotentialWeightedMeasure
      (riemannianVolumeMeasure (I := I) (M := M) g) f
    have hmeas :
        AEMeasurable
          (fun x : M => ENNReal.ofReal (expNegPotentialDensity f x))
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
      (ENNReal.continuous_ofReal.comp
        (expNegPotentialDensity_contMDiff (I := I) hf).continuous).aemeasurable
    have hDqI : Integrable (fun x : M => ΔG (I := I) g ⟨_, hq⟩ x) μw :=
      weighted_int (I := I) g hf (Δ_g_contMDiff (I := I) g ⟨_, hq⟩).continuous
    have hqzI : Integrable (fun x : M => q x * z x) μw :=
      weighted_int (I := I) g hf (hq.mul hz).continuous
    have hDLI : Integrable (fun x : M => ΔG (I := I) g ⟨_, hL⟩ x) μw :=
      weighted_int (I := I) g hf (Δ_g_contMDiff (I := I) g ⟨_, hL⟩).continuous
    have hLzI : Integrable (fun x : M => L x * z x) μw :=
      weighted_int (I := I) g hf (hL.mul hz).continuous
    have hA0I : Integrable A0 μw := weighted_int (I := I) g hf hA0.continuous
    have hA1I : Integrable A1 μw := weighted_int (I := I) g hf hA1.continuous
    have hA2I : Integrable A2 μw := weighted_int (I := I) g hf hA2.continuous
    have hqGreen := weightedGreen (I := I) g hf hq hmeas
    have hqRight :
        (∫ x, q x * (-ΔG (I := I) g ⟨_, hf⟩ x + q x) ∂μw) =
          -(∫ x, q x * z x ∂μw) := by
      calc
        (∫ x, q x * (-ΔG (I := I) g ⟨_, hf⟩ x + q x) ∂μw) =
            ∫ x, -(q x * z x) ∂μw := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            dsimp only [z, L]
            ring
        _ = -(∫ x, q x * z x ∂μw) := by rw [integral_neg]
    have hA0zero : (∫ x, A0 x ∂μw) = 0 := by
      have hraw :
          (∫ x, ΔG (I := I) g ⟨_, hq⟩ x + q x * z x ∂μw) = 0 := by
        rw [integral_add hDqI hqzI, hqGreen, hqRight]
        ring
      dsimp only [A0]
      rw [integral_const_mul, hraw]
      ring
    have hA1zero : (∫ x, A1 x ∂μw) = 0 := by
      simpa only [A1, cross, L, μw] using
        (weighted_grad_zero (I := I) g hf hL)
    have hLGreen := weightedGreen (I := I) g hf hL hmeas
    have hLRight :
        (∫ x, L x * (-ΔG (I := I) g ⟨_, hf⟩ x + q x) ∂μw) =
          -(∫ x, L x * z x ∂μw) := by
      calc
        (∫ x, L x * (-ΔG (I := I) g ⟨_, hf⟩ x + q x) ∂μw) =
            ∫ x, -(L x * z x) ∂μw := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            dsimp only [z, L]
            ring
        _ = -(∫ x, L x * z x ∂μw) := by rw [integral_neg]
    have hA2zero : (∫ x, A2 x ∂μw) = 0 := by
      dsimp only [A2]
      rw [integral_add hDLI hLzI, hLGreen, hLRight]
      ring
    have hpoint : ∀ x : M,
        normSq0S (I := I) g x 2
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) +
            metricRicciAt (I := I) (M := M) g x
              (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)) -
            (ΔG (I := I) g ⟨_, hf⟩ x - q x) ^ 2 -
            (1 / 2 : Real) * q x * (ΔG (I := I) g ⟨_, hf⟩ x - q x) =
          A0 x + A1 x - A2 x := by
      intro x
      have hHess :
          normSq0S (I := I) g x 2
              (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x) =
            chartHessFrobeniusSq (I := I) g f x := by
        simpa only [leviHessSec, metricCov] using
          (hessSec_normSq (I := I) g hf x)
      have hRic :
          metricRicciAt (I := I) (M := M) g x
              (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)) =
            ricciTensor (I := I) g x
              (gradFun (I := I) g f x) (gradFun (I := I) g f x) := by
        simpa only [grad_g_mk_apply, gradient_eq_gradFun] using
          (metricRicciAt_apply_eq_ricciTensor (I := I) g x
            (gradG (I := I) g ⟨_, hf⟩ x) (gradG (I := I) g ⟨_, hf⟩ x))
      have hsymm :
          g.inner x (gradFun (I := I) g f x)
              (gradFun (I := I) g L x) = cross x := by
        dsimp only [cross]
        simp only [grad_g_mk_apply, gradient_eq_gradFun]
        exact g.symm x _ _
      have hB := bochner_pointwise_concrete_metric (I := I) g hf x
      rw [← hHess, ← hRic, hsymm] at hB
      have hB' :
          ΔG (I := I) g ⟨_, hq⟩ x =
            2 * normSq0S (I := I) g x 2
                (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                  (metricCov_smooth (I := I) (M := M) g) f hf x) +
              2 * metricRicciAt (I := I) (M := M) g x
                (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x)) +
              2 * cross x := by
        change ΔG (I := I) g
            ⟨normGradSqFun (I := I) g f,
              normGradSqFun_contMDiff (I := I) g hf⟩ x = _
        exact hB
      have hHR :
          normSq0S (I := I) g x 2
                (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                  (metricCov_smooth (I := I) (M := M) g) f hf x) +
              metricRicciAt (I := I) (M := M) g x
                (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x)) =
            (1 / 2 : Real) * ΔG (I := I) g ⟨_, hq⟩ x - cross x := by
        linarith [hB']
      rw [hHR]
      dsimp only [A0, A1, A2, z, L]
      ring
    calc
      (∫ x,
          (normSq0S (I := I) g x 2
                (hessianSec (I := I) (metricCov (I := I) (M := M) g)
                  (metricCov_smooth (I := I) (M := M) g) f hf x) +
            metricRicciAt (I := I) (M := M) g x
              (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x)) -
            (ΔG (I := I) g ⟨_, hf⟩ x -
                g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x)) ^ 2 -
            (1 / 2 : Real) *
              g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                (gradG (I := I) g ⟨_, hf⟩ x) *
              (ΔG (I := I) g ⟨_, hf⟩ x -
                g.inner x (gradG (I := I) g ⟨_, hf⟩ x)
                  (gradG (I := I) g ⟨_, hf⟩ x))) ∂μw) =
          ∫ x, A0 x + A1 x - A2 x ∂μw := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simpa only [q] using hpoint x
      _ = ∫ x, ((A0 + A1) - A2) x ∂μw := by rfl
      _ = (∫ x, (A0 + A1) x ∂μw) - (∫ x, A2 x ∂μw) := by
        exact integral_sub (hA0I.add hA1I) hA2I
      _ = (∫ x, A0 x ∂μw) + (∫ x, A1 x ∂μw) - (∫ x, A2 x ∂μw) := by
        have hadd :
            (∫ x, (A0 + A1) x ∂μw) =
              (∫ x, A0 x ∂μw) + (∫ x, A1 x ∂μw) :=
          integral_add hA0I hA1I
        exact congrArg (fun r : Real => r - ∫ x, A2 x ∂μw) hadd
      _ = 0 := by rw [hA0zero, hA1zero, hA2zero]; ring

theorem weighted_w_square [I.Boundaryless] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    {s : Real} (hs : 0 < s) :
    let n := Module.finrank Real E
    let R : M -> Real := metricScalarAt (I := I) (M := M) g
    let q : M -> Real := fun x =>
      g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x)
    let L : M -> Real := ΔG (I := I) g ⟨_, hf⟩
    let z : M -> Real := fun x => L x - q x
    let ft : M -> Real := fun x => z x + R x - (n : Real) / (2 * s)
    let Rt : M -> Real := fun x =>
      -(ΔG (I := I) g ⟨_, (metricScalar_smooth (I := I) (M := M) g)⟩ x +
        2 * normSq0S (I := I) g x 2 (metricRicciAt (I := I) (M := M) g x))
    let qt : M -> Real := fun x =>
      (-2 : Real) * metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (gradientFun (I := I) g f x)
            (gradientFun (I := I) g f x)) +
        2 * g.inner x (gradientFun (I := I) g ft x)
          (gradientFun (I := I) g f x)
    (∫ x,
        (R x + q x + s * (Rt x + qt x) + ft x +
          (s * (R x + q x) + f x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R x))
      ∂(expNegPotentialWeightedMeasure
          (riemannianVolumeMeasure (I := I) (M := M) g) f)) =
      -2 * s *
        ∫ x,
          normSq0S (I := I) g x 2
            (metricRicciAt (I := I) (M := M) g x +
              hessianSec (I := I) (metricCov (I := I) (M := M) g)
                (metricCov_smooth (I := I) (M := M) g) f hf x -
              (1 / (2 * s)) • metricTensor0S (I := I) g x)
        ∂(expNegPotentialWeightedMeasure
            (riemannianVolumeMeasure (I := I) (M := M) g) f) := by
  classical
  dsimp only
  let n := Module.finrank Real E
  let R : M -> Real := metricScalarAt (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let Hess := hessianSec (I := I) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) f hf
  let q : M -> Real := fun x =>
    g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x)
  let L : M -> Real := ΔG (I := I) g ⟨_, hf⟩
  let z : M -> Real := fun x => L x - q x
  let ft : M -> Real := fun x => z x + R x - (n : Real) / (2 * s)
  let Rt : M -> Real := fun x =>
    -(ΔG (I := I) g ⟨_, (metricScalar_smooth (I := I) (M := M) g)⟩ x +
      2 * normSq0S (I := I) g x 2 (Ric x))
  let qt : M -> Real := fun x =>
    (-2 : Real) * Ric x
        (vec2 (I := I) (gradientFun (I := I) g f x)
          (gradientFun (I := I) g f x)) +
      2 * g.inner x (gradientFun (I := I) g ft x)
        (gradientFun (I := I) g f x)
  let μw := expNegPotentialWeightedMeasure
    (riemannianVolumeMeasure (I := I) (M := M) g) f
  have hR : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) R := by
    simpa only [R] using metricScalar_smooth (I := I) (M := M) g
  by_cases hdim : Module.finrank Real E = 0
  · have hLap0 (a : M -> Real)
        (ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a) (x : M) :
        ΔG (I := I) g ⟨_, ha⟩ x = 0 := by
      have hunivE :
          (Finset.univ : Finset (Fin (Module.finrank Real E))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have hi : i.val < 0 := by simpa only [hdim] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      change divergenceG (I := I) g
        (gradG (I := I) g (⟨a, ha⟩ : C^∞⟮I, M; Real⟯)) x = 0
      rw [divergence_g_def, localDivergence_def, hunivE]
      simp
    have hNorm0 (x : M)
        (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2 x) :
        normSq0S (I := I) g x 2 A = 0 := by
      have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
      let basis := Module.finBasis Real (TangentSpace I x)
      let gInv : Fin (Module.finrank Real (TangentSpace I x)) ->
          Fin (Module.finrank Real (TangentSpace I x)) -> Real := fun _ _ => 0
      have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      have hunivT :
          (Finset.univ : Finset (Fin (Module.finrank Real (TangentSpace I x)))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      rw [normSq0S_two_eq_coord (I := I) g x basis gInv hinv, hunivT]
      simp
    have hR0 (x : M) : R x = 0 := by
      have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
      let basis := Module.finBasis Real (TangentSpace I x)
      let gInv : Fin (Module.finrank Real (TangentSpace I x)) ->
          Fin (Module.finrank Real (TangentSpace I x)) -> Real := fun _ _ => 0
      have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      have hunivT :
          (Finset.univ : Finset (Fin (Module.finrank Real (TangentSpace I x)))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i _
        have hi : i.val < 0 := by simpa only [htang] using i.isLt
        exact (Nat.not_lt_zero _ hi).elim
      dsimp only [R]
      rw [metricScalarAt_def,
        metricTracePair0SAt_eq_sum_basis (I := I) g basis gInv hinv,
        hunivT]
      simp
    have hq0 (x : M) : q x = 0 := by
      have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
      let hSubsingleton : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp htang
      let _ := hSubsingleton
      have hgrad : gradientFun (I := I) g f x = 0 := Subsingleton.elim _ _
      dsimp only [q]
      rw [hgrad, (g.inner x).map_zero, zero_apply]
    have hft0 (x : M) : ft x = 0 := by
      dsimp only [ft, z]
      have hL0 : L x = 0 := by simpa only [L] using hLap0 f hf x
      rw [hL0, hq0 x, hR0 x]
      simp [n, hdim]
    have hRt0 (x : M) : Rt x = 0 := by
      dsimp only [Rt]
      rw [hLap0 R hR x, hNorm0 x (Ric x)]
      ring
    have hqt0 (x : M) : qt x = 0 := by
      have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
      let hSubsingleton : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp htang
      let _ := hSubsingleton
      have hgrad : gradientFun (I := I) g f x = 0 := Subsingleton.elim _ _
      have hgradft : gradientFun (I := I) g ft x = 0 := Subsingleton.elim _ _
      have hRic : Ric x (vec2 (I := I) (0 : TangentSpace I x) 0) = 0 := by
        exact (Ric x).map_coord_zero (i := 0) (by simp [vec2])
      have hinner :
          g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
        rw [(g.inner x).map_zero, zero_apply]
      dsimp only [qt]
      rw [hgrad, hgradft, hRic, hinner]
      ring
    let Sq0 : M -> Real := fun x =>
      normSq0S (I := I) g x 2
        (Ric x + Hess x - (1 / (2 * s)) • metricTensor0S (I := I) g x)
    have hSq0 (x : M) : Sq0 x = 0 := by
      exact hNorm0 x _
    have hraw0 (x : M) :
        R x + q x + s * (Rt x + qt x) + ft x +
            (s * (R x + q x) + f x - (n : Real)) *
              (-((n : Real) / (2 * s)) - ft x + R x) = 0 := by
      rw [hR0 x, hq0 x, hRt0 x, hqt0 x, hft0 x]
      simp [n, hdim]
    have hleft :
        (∫ x,
          (R x + q x + s * (Rt x + qt x) + ft x +
            (s * (R x + q x) + f x - (n : Real)) *
              (-((n : Real) / (2 * s)) - ft x + R x)) ∂μw) = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall hraw0
    have hright : (∫ x, Sq0 x ∂μw) = 0 := by
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall hSq0
    change
      (∫ x,
        (R x + q x + s * (Rt x + qt x) + ft x +
          (s * (R x + q x) + f x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R x)) ∂μw) =
        -2 * s * ∫ x, Sq0 x ∂μw
    rw [hleft, hright]
    ring
  let hNeZero : NeZero (Module.finrank Real E) := ⟨hdim⟩
  let _ := hNeZero
  have hq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) q := by
    change ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (normGradSqFun (I := I) g f)
    exact normGradSqFun_contMDiff (I := I) g hf
  have hL : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) L := by
    simpa only [L] using Δ_g_contMDiff (I := I) g ⟨_, hf⟩
  have hz : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) z := by
    exact hL.sub hq
  have hft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ft := by
    exact (hz.add hR).sub contMDiff_const
  have hmeas :
      AEMeasurable
        (fun x : M => ENNReal.ofReal (expNegPotentialDensity f x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hf).continuous).aemeasurable
  have hZG (a : M -> Real)
      (ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a) :
      (∫ x,
          (ΔG (I := I) g ⟨_, ha⟩ x -
            g.inner x (gradG (I := I) g ⟨_, ha⟩ x) (gradG (I := I) g ⟨_, hf⟩ x))
        ∂μw) = 0 := by
    simpa only [μw] using weighted_grad_zero (I := I) g hf ha
  have hWG (a : M -> Real)
      (ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a) :
      (∫ x, (ΔG (I := I) g ⟨_, ha⟩ x + a x * z x) ∂μw) = 0 := by
    have hDaI : Integrable (fun x : M => ΔG (I := I) g ⟨_, ha⟩ x) μw := by
      simpa only [μw] using weighted_int (I := I) g hf
        (Δ_g_contMDiff (I := I) g ⟨_, ha⟩).continuous
    have hazI : Integrable (fun x : M => a x * z x) μw := by
      change Integrable (a * z) μw
      simpa only [μw] using weighted_int (I := I) g hf (ha.mul hz).continuous
    have hgreen :
        (∫ x, ΔG (I := I) g ⟨_, ha⟩ x ∂μw) =
          ∫ x, a x * (-L x + q x) ∂μw := by
      simpa only [μw, L, q, grad_g_mk_apply, gradient_eq_gradFun] using
        weightedGreen (I := I) g hf ha hmeas
    calc
      (∫ x, (ΔG (I := I) g ⟨_, ha⟩ x + a x * z x) ∂μw) =
          (∫ x, ΔG (I := I) g ⟨_, ha⟩ x ∂μw) +
            ∫ x, a x * z x ∂μw := integral_add hDaI hazI
      _ = (∫ x, a x * (-L x + q x) ∂μw) +
            ∫ x, a x * z x ∂μw := by rw [hgreen]
      _ = (∫ x, -(a x * z x) ∂μw) +
            ∫ x, a x * z x ∂μw := by
          congr 1
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            dsimp only [z]
            ring
      _ = -(∫ x, a x * z x ∂μw) +
            ∫ x, a x * z x ∂μw := by rw [integral_neg]
      _ = 0 := by ring
  let RicGrad : M -> Real := fun x =>
    Ric x (vec2 (I := I) (gradientFun (I := I) g f x)
      (gradientFun (I := I) g f x))
  let C : M -> Real := fun x => inner02 (I := I) g x (Ric x) (Hess x)
  let HB : M -> Real := fun x =>
    normSq0S (I := I) g x 2 (Hess x) + RicGrad x - z x ^ 2 -
      (1 / 2 : Real) * q x * z x
  let HS : M -> Real := fun x =>
    C x - RicGrad x - (1 / 2 : Real) * R x * z x
  let Zft : M -> Real := fun x =>
    ΔG (I := I) g ⟨_, hft⟩ x -
      g.inner x (gradG (I := I) g ⟨_, hft⟩ x) (gradG (I := I) g ⟨_, hf⟩ x)
  let Wft : M -> Real := fun x => ΔG (I := I) g ⟨_, hft⟩ x + ft x * z x
  let WR : M -> Real := fun x => ΔG (I := I) g ⟨_, hR⟩ x + R x * z x
  let Wf : M -> Real := fun x => ΔG (I := I) g ⟨_, hf⟩ x + f x * z x
  let Zf : M -> Real := fun x =>
    ΔG (I := I) g ⟨_, hf⟩ x -
      g.inner x (gradG (I := I) g ⟨_, hf⟩ x) (gradG (I := I) g ⟨_, hf⟩ x)
  let Sq : M -> Real := fun x =>
    normSq0S (I := I) g x 2
      (Ric x + Hess x - (1 / (2 * s)) • metricTensor0S (I := I) g x)
  let Correction : M -> Real := fun x =>
    ((((((2 * s) * HB x + (4 * s) * HS x) + (-2 * s) * Zft x) +
      (2 * s) * Wft x) + (-s) * WR x) + (-1) * Wf x) +
      (2 * (n : Real)) * Zf x
  have hRicGrad : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) RicGrad := by
    have hact := tangentSectionAction_contMDiff (I := I)
      (ricDriftVec (I := I) g hf) hf
    have hRq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x : M => (1 / 2 : Real) * R x * q x) :=
      (contMDiff_const.mul hR).mul hq
    refine (hact.add hRq).congr ?_
    intro x
    simp only [Pi.add_apply]
    rw [ricDriftAct (I := I) g hf x]
    simp only [RicGrad, Ric, R, q, metricRicci_apply, grad_g_mk_apply,
      gradient_eq_gradFun]
    ring
  have hHB : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) HB := by
    have hHessNorm := normSq02_smooth (I := I) g Hess
    have hhalfqz : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x : M => (1 / 2 : Real) * q x * z x) :=
      (contMDiff_const.mul hq).mul hz
    refine (((hHessNorm.add hRicGrad).sub (hz.pow 2)).sub hhalfqz).congr ?_
    intro x
    rfl
  have hHS : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) HS := by
    have hd := divergence_g_contMDiff (I := I) g (ricDriftVec (I := I) g hf)
    have ha := tangentSectionAction_contMDiff (I := I)
      (ricDriftVec (I := I) g hf) hf
    refine (hd.sub ha).congr ?_
    intro x
    rw [ricDriftDiv (I := I) g hf x, ricDriftAct (I := I) g hf x]
    simp only [HS, C, RicGrad, Ric, Hess, R, L, q, z,
      metricRicci_apply, grad_g_mk_apply, gradient_eq_gradFun]
    ring
  have hZGsm (a : M -> Real)
      (ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a) :
      ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => ΔG (I := I) g ⟨_, ha⟩ x -
          g.inner x (gradG (I := I) g ⟨_, ha⟩ x) (gradG (I := I) g ⟨_, hf⟩ x)) :=
    (Δ_g_contMDiff (I := I) g ⟨_, ha⟩).sub
      (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
        (gradG (I := I) g ⟨_, ha⟩) (gradG (I := I) g ⟨_, hf⟩))
  have hWGsm (a : M -> Real)
      (ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a) :
      ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => ΔG (I := I) g ⟨_, ha⟩ x + a x * z x) :=
    (Δ_g_contMDiff (I := I) g ⟨_, ha⟩).add (ha.mul hz)
  have hZft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Zft := by
    simpa only [Zft] using hZGsm ft hft
  have hWft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Wft := by
    simpa only [Wft] using hWGsm ft hft
  have hWR : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) WR := by
    simpa only [WR] using hWGsm R hR
  have hWf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Wf := by
    simpa only [Wf] using hWGsm f hf
  have hZf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Zf := by
    simpa only [Zf] using hZGsm f hf
  have hmetric (x : M) :
      metricTensorField (I := I) g x = metricTensor0S (I := I) g x := by
    ext v
    rw [metricTensorField_apply, metricTensor0S_apply]
  let K : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
    Ric + Hess - (1 / (2 * s)) • metricTensorField (I := I) g
  have hSq : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Sq := by
    have hK := normSq02_smooth (I := I) g K
    refine hK.congr ?_
    intro x
    change
      normSq0S (I := I) g x 2
          (Ric x + Hess x - (1 / (2 * s)) • metricTensor0S (I := I) g x) =
        normSq0S (I := I) g x 2
          (Ric x + Hess x - (1 / (2 * s)) • metricTensorField (I := I) g x)
    rw [hmetric x]
  have hmc : IsMetricCompatible (I := I)
      (metricCov (I := I) (M := M) g) g := by
    simpa only [metricCov] using
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  have hHtrace (x : M) :
      metricTracePair0SAt (I := I) g (Hess x) = L x := by
    have htrace :=
      (scalarLap_smooth (I := I) (M := M)
        (metricCov (I := I) (M := M) g)
        (metricCov_smooth (I := I) (M := M) g)
        g hmc (x := x) f hf).eq_trace
    calc
      metricTracePair0SAt (I := I) g (Hess x) =
          laplacian (I := I) (metricCov (I := I) (M := M) g) g f x := by
        simpa only [Hess, scalarLapTraceAt_eq_pair] using htrace.symm
      _ = ΔG (I := I) g ⟨_, hf⟩ x := by
        simpa only [metricCov, LeviCivita] using
          (laplacian_levi_eq (I := I) g hf x)
      _ = L x := rfl
  have hRtrace (x : M) :
      metricTracePair0SAt (I := I) g (Ric x) = R x := by
    simpa only [Ric, R, metricRicci_apply] using
      (metricScalarAt_def (I := I) (M := M) g x).symm
  have hsq (x : M) :=
    norm_sq_shift (I := I) g (Ric x) (Hess x)
      (1 / (2 * s)) (R x) (L x) (hRtrace x) (hHtrace x)
  have hHBzero : (∫ x, HB x ∂μw) = 0 := by
    simpa only [HB, RicGrad, Ric, Hess, q, L, z, μw,
      metricRicci_apply, grad_g_mk_apply, gradient_eq_gradFun] using
      weighted_bochner (I := I) g hf
  have hHSzero : (∫ x, HS x ∂μw) = 0 := by
    simpa only [HS, C, RicGrad, Ric, Hess, R, q, L, z, μw,
      metricRicci_apply, grad_g_mk_apply, gradient_eq_gradFun] using
      weighted_hess_split (I := I) g hf
  have hZftzero : (∫ x, Zft x ∂μw) = 0 := by
    simpa only [Zft] using hZG ft hft
  have hWftzero : (∫ x, Wft x ∂μw) = 0 := by
    simpa only [Wft] using hWG ft hft
  have hWRzero : (∫ x, WR x ∂μw) = 0 := by
    simpa only [WR] using hWG R hR
  have hWfzero : (∫ x, Wf x ∂μw) = 0 := by
    simpa only [Wf] using hWG f hf
  have hZfzero : (∫ x, Zf x ∂μw) = 0 := by
    simpa only [Zf] using hZG f hf
  have hHBI : Integrable HB μw := by
    simpa only [μw] using weighted_int (I := I) g hf hHB.continuous
  have hHSI : Integrable HS μw := by
    simpa only [μw] using weighted_int (I := I) g hf hHS.continuous
  have hZftI : Integrable Zft μw := by
    simpa only [μw] using weighted_int (I := I) g hf hZft.continuous
  have hWftI : Integrable Wft μw := by
    simpa only [μw] using weighted_int (I := I) g hf hWft.continuous
  have hWRI : Integrable WR μw := by
    simpa only [μw] using weighted_int (I := I) g hf hWR.continuous
  have hWfI : Integrable Wf μw := by
    simpa only [μw] using weighted_int (I := I) g hf hWf.continuous
  have hZfI : Integrable Zf μw := by
    simpa only [μw] using weighted_int (I := I) g hf hZf.continuous
  have hSqI : Integrable Sq μw := by
    simpa only [μw] using weighted_int (I := I) g hf hSq.continuous
  have hCorrection : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) Correction := by
    have h0 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (2 * s) * HB x) := contMDiff_const.mul hHB
    have h1 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (4 * s) * HS x) := contMDiff_const.mul hHS
    have h2 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (-2 * s) * Zft x) := contMDiff_const.mul hZft
    have h3 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (2 * s) * Wft x) := contMDiff_const.mul hWft
    have h4 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (-s) * WR x) := contMDiff_const.mul hWR
    have h5 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (-1) * Wf x) := contMDiff_const.mul hWf
    have h6 : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun x => (2 * (n : Real)) * Zf x) := contMDiff_const.mul hZf
    refine (((((h0.add h1).add h2).add h3).add h4).add h5).add h6 |>.congr ?_
    intro x
    rfl
  have hCorrectionI : Integrable Correction μw := by
    simpa only [μw] using weighted_int (I := I) g hf hCorrection.continuous
  have hCorrzero : (∫ x, Correction x ∂μw) = 0 := by
    simpa only [Correction] using int7_zero (μ := μw)
      hHBI hHSI hZftI hWftI hWRI hWfI hZfI
      hHBzero hHSzero hZftzero hWftzero hWRzero hWfzero hZfzero
      (2 * s) (4 * s) (-2 * s) (2 * s) (-s) (-1) (2 * (n : Real))
  have hpoint (x : M) :
      R x + q x + s * (Rt x + qt x) + ft x +
          (s * (R x + q x) + f x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R x) =
        (-2 * s) * Sq x + Correction x := by
    dsimp only [Sq, Correction, HB, HS, C, RicGrad, Zft, Wft, WR, Wf, Zf,
      Rt, qt]
    rw [hsq x]
    dsimp only [R, L, n]
    simp only [grad_g_mk_apply, gradient_eq_gradFun]
    rw [show ft x = z x + R x - (n : Real) / (2 * s) from rfl]
    dsimp only [z, L, q, R, n]
    simp only [gradient_eq_gradFun]
    field_simp [ne_of_gt hs]
    ring
  change
    (∫ x,
        (R x + q x + s * (Rt x + qt x) + ft x +
          (s * (R x + q x) + f x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R x)) ∂μw) =
      -2 * s * ∫ x, Sq x ∂μw
  calc
    (∫ x,
        (R x + q x + s * (Rt x + qt x) + ft x +
          (s * (R x + q x) + f x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R x)) ∂μw) =
        ∫ x, ((-2 * s) * Sq x + Correction x) ∂μw := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ x, (-2 * s) * Sq x ∂μw) + ∫ x, Correction x ∂μw := by
      exact integral_add (hSqI.const_mul (-2 * s)) hCorrectionI
    _ = (-2 * s) * (∫ x, Sq x ∂μw) + 0 := by
      rw [integral_const_mul, hCorrzero]
    _ = -2 * s * ∫ x, Sq x ∂μw := by ring

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/WeightedHessian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Monotonicity.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Bundle Filter MeasureTheory DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

universe u uE uH

variable {M : Type u}

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem w_rev_hasDerivAt
    [I.Boundaryless] [CompactSpace M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (n : Nat)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) :
    let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    let ft : M -> Real := fun x =>
      laplacianAt (I := I) G s (f s) x - q s x + R s x -
        (n : Real) / (2 * s)
    let Rt : M -> Real := fun x =>
      -(laplacianAt (I := I) G s (R s) x +
        2 * normSq0S (I := I) (G.metric s) x 2 (S.ricci (T - s) x))
    let qt : M -> Real := fun x =>
      (-2 : Real) * S.ricciAt (T - s) x
          (vec2
            (gradientFun (I := I) (G.metric s) (f s) x)
            (gradientFun (I := I) (G.metric s) (f s) x)) +
        2 * (G.metric s).inner x
          (gradientFun (I := I) (G.metric s) ft x)
          (gradientFun (I := I) (G.metric s) (f s) x)
    WEntropyHasFirstVariationAt
      (volumeMeasureFamily (I := I) (M := M) G) n (fun r : Real => r)
      R q f s
      (∫ x,
        wEntropyWeightedIntegralVariationIntegrand n s 1
          (f s) ft (fun y => 2 * R s y)
          (wEntropyBracket n s (R s) (q s) (f s))
          (wEntropyBracketVariation s 1 (R s) Rt (q s) qt ft) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s)) := by
  dsimp only
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  have huScalar : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr G
      (fun r x => -S.scalar (T - r) x) u := by
    simpa only [G, conjCoeff_apply] using hu
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
  let q : Real -> M -> Real := fun r x =>
    (G.metric r).inner x
      (gradientFun (I := I) (G.metric r) (f r) x)
      (gradientFun (I := I) (G.metric r) (f r) x)
  let ft : M -> Real := fun x =>
    laplacianAt (I := I) G s (f s) x - q s x + R s x -
      (n : Real) / (2 * s)
  let Rt : M -> Real := fun x =>
    -(laplacianAt (I := I) G s (R s) x +
      2 * normSq0S (I := I) (G.metric s) x 2 (S.ricci (T - s) x))
  let qt : M -> Real := fun x =>
    (-2 : Real) * S.ricciAt (T - s) x
        (vec2
          (gradientFun (I := I) (G.metric s) (f s) x)
          (gradientFun (I := I) (G.metric s) (f s) x)) +
      2 * (G.metric s).inner x
        (gradientFun (I := I) (G.metric s) ft x)
        (gradientFun (I := I) (G.metric s) (f s) x)
  let U : Set Real :=
    (Dr.regular ∩ Set.Ioi (0 : Real)) ∩ {r : Real | T - r ∈ D.regular}
  have hUo : IsOpen U := by
    dsimp only [U]
    exact (Dr.regular_isOpen.inter isOpen_Ioi).inter
      (D.regular_isOpen.preimage (continuous_const.sub continuous_id))
  have hsU : s ∈ U := ⟨⟨hs, hspos⟩, hTs⟩
  have hUmap : Set.MapsTo (fun r : Real => T - r) U D.regular := by
    intro r hr
    exact hr.2
  have hgram (x₀ : M) (i j : Fin (Module.finrank Real E)) :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    simpa only [G] using
      revGram_smooth (I := I) (M := M) (S := S) hS T hUmap x₀ i j
  have hf :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => f p.1 p.2) (U ×ˢ Set.univ) := by
    have h := potential_joint (I := I) Dr G
      (fun r x => -S.scalar (T - r) x) u n huScalar hpos
    simpa only [f] using h.mono
      (Set.prod_mono (s₁ := U) (fun _ hr => hr.1) Set.Subset.rfl)
  have hrev :
      ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (T - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hR :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => R p.1 p.2) (U ×ˢ Set.univ) := by
    have h := (scalar_joint (I := I) S hS).comp hrev.contMDiffOn
      (fun p (hp : p ∈ U ×ˢ Set.univ) =>
        ⟨hUmap hp.1, Set.mem_univ p.2⟩)
    simpa only [R, Function.comp_def] using h
  have hq :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => q p.1 p.2) (U ×ˢ Set.univ) := by
    simpa only [q] using
      gradSq_joint (I := I) G.metric hUo hgram f hf
  have huU :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => u p.1 p.2) (U ×ˢ Set.univ) :=
    huScalar.jointSmooth.mono
      (Set.prod_mono (fun _ hr => hr.1.1) Set.Subset.rfl)
  have hdens :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => perelmanDensity n p.1 (f p.1) p.2)
        (U ×ˢ Set.univ) := by
    refine huU.congr ?_
    intro p hp
    have heq := density_potential n (u p.1) hp.1.1.2 (hpos p.1 hp.1.1)
    simpa only [f] using congrFun heq p.2
  have htau :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => p.1) (U ×ˢ Set.univ) :=
    contMDiffOn_fst
  have hn :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun _ : Real × M => (n : Real)) (U ×ˢ Set.univ) :=
    contMDiffOn_const
  have hbracket :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          wEntropyBracket n p.1 (R p.1) (q p.1) (f p.1) p.2)
        (U ×ˢ Set.univ) := by
    with_unfolding_all
      exact ((htau.mul (hR.add hq)).add hf).sub hn
  have hintegrand :
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          perelmanDensity n p.1 (f p.1) p.2 *
            wEntropyBracket n p.1 (R p.1) (q p.1) (f p.1) p.2)
        (U ×ˢ Set.univ) :=
    hdens.mul hbracket
  have hft (x : M) :
      HasDerivAt (fun r : Real => f r x) (ft x) s := by
    simpa only [f, ft, q, R, G, sub_neg_eq_add] using
      potential_pde (I := I) Dr G
        (fun r y => -S.scalar (T - r) y) u n huScalar hs hspos
        (hpos s ⟨hs, hspos⟩) x
  have hRt (x : M) :
      HasDerivAt (fun r : Real => R r x) (Rt x) s := by
    simpa only [R, Rt, G] using
      revScalar_time (I := I) S hS T s hTs x
  have hqt (x : M) :
      HasDerivAt (fun r : Real => q r x) (qt x) s := by
    simpa only [q, qt, f, ft, R, G, sub_neg_eq_add] using
      revGradSq_time (I := I) S hS T
        (fun r y => -S.scalar (T - r) y) u n huScalar hpos hs hspos hTs x
  have htrace (x : M) :
      traceTimeDerivMetricAt (I := I) G s x = 2 * R s x := by
    simpa only [G, R] using
      revTrace_eq (I := I) (M := M) (S := S) hS T s hTs x
  have hbaseEq :
      (fun r : Real =>
        wFunctional (volumeMeasureFamily (I := I) (M := M) G r) n r
          (R r) (q r) (f r)) =ᶠ[nhds s]
        (fun r : Real =>
          ∫ x, perelmanDensity n r (f r) x *
            wEntropyBracket n r (R r) (q r) (f r) x
          ∂(volumeMeasureFamily (I := I) (M := M) G r)) := by
    filter_upwards [hUo.mem_nhds hsU] with r hr
    have hdensity : perelmanDensity n r (f r) = u r := by
      simpa only [f] using
        density_potential n (u r) hr.1.2 (hpos r hr.1)
    have hcont : Continuous (perelmanDensity n r (f r)) := by
      rw [hdensity]
      exact (huScalar.sliceSmooth r (Dr.regular_subset hr.1.1)).continuous
    have hmeas : AEMeasurable
        (fun x : M => ENNReal.ofReal (perelmanDensity n r (f r) x))
        (volumeMeasureFamily (I := I) (M := M) G r) :=
      (ENNReal.continuous_ofReal.comp hcont).aemeasurable
    exact wFunctional_base
      (volumeMeasureFamily (I := I) (M := M) G r) n r
      (R r) (q r) (f r) hr.1.2.le hmeas
  have hvar := first_var_joint (I := I) (M := M)
    (g_fam := G.metric)
    (f := fun r x => perelmanDensity n r (f r) x *
      wEntropyBracket n r (R r) (q r) (f r) x)
    hUo hsU hgram hintegrand
  have hbase :
      HasDerivAt
        (fun r : Real =>
          ∫ x, perelmanDensity n r (f r) x *
            wEntropyBracket n r (R r) (q r) (f r) x
          ∂(volumeMeasureFamily (I := I) (M := M) G r))
        (∫ x,
          wEntropyWeightedIntegralVariationIntegrand n s 1
            (f s) ft (fun y => 2 * R s y)
            (wEntropyBracket n s (R s) (q s) (f s))
            (wEntropyBracketVariation s 1 (R s) Rt (q s) qt ft) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s)) s := by
    refine hvar.congr_deriv ?_
    apply integral_congr_ae
    filter_upwards with x
    have hdensDeriv := perelmanDensity_hasDerivAt
      (M := M) (n := n) (tauPath := fun r : Real => r)
      (potentialPath := f) (s0 := s) (tau := s) (tauVariation := 1)
      rfl hspos (hasDerivAt_id (x := s)) hft x
    have hbracketDeriv := wEntropyBracket_hasDerivAt
      (M := M) (n := n) (tauPath := fun r : Real => r)
      (scalarCurvaturePath := R) (gradPotentialNormSqPath := q)
      (potentialPath := f) (s0 := s) (tau := s) (tauVariation := 1)
      rfl (hasDerivAt_id (x := s)) hRt hqt hft x
    have hderiv := (hdensDeriv.mul hbracketDeriv).deriv
    change
      deriv
          ((fun r : Real => perelmanDensity n r (f r) x) *
            fun r : Real => wEntropyBracket n r (R r) (q r) (f r) x) s +
          (1 / 2) * traceTimeDerivMetricAt (I := I) G s x *
            (perelmanDensity n s (f s) x *
              wEntropyBracket n s (R s) (q s) (f s) x) =
        wEntropyWeightedIntegralVariationIntegrand n s 1
          (f s) ft (fun y => 2 * R s y)
          (wEntropyBracket n s (R s) (q s) (f s))
          (wEntropyBracketVariation s 1 (R s) Rt (q s) qt ft) x
    rw [hderiv, htrace x]
    unfold wEntropyWeightedIntegralVariationIntegrand
      wEntropyWeightedMeasureVariationFactor
    ring
  have hout := WEntropyHasFirstVariationAt_of_baseIntegral_hasDerivAt
    (M := M)
    (muPath := volumeMeasureFamily (I := I) (M := M) G)
    (n := n) (tauPath := fun r : Real => r)
    (scalarCurvaturePath := R) (gradPotentialNormSqPath := q)
    (potentialPath := f) (s0 := s)
    hbaseEq hbase
  simpa only [G, f, R, q, ft, Rt, qt] using hout

theorem w_rev_square
    [I.Boundaryless] [CompactSpace M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) :
    let n := Module.finrank Real E
    let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    let hf : ContMDiff I 𝓘(Real, Real) ∞ (f s) := by
      simpa only [f] using
        potential_slice (I := I) Dr G
          (fun r x =>
            (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x)
          u n hu hs hspos (hpos s ⟨hs, hspos⟩)
    let Sq : M -> Real := fun x =>
      normSq0S (I := I) (G.metric s) x 2
        (metricRicciAt (I := I) (M := M) (G.metric s) x +
          hessianSec (I := I)
            (metricCov (I := I) (M := M) (G.metric s))
            (metricCov_smooth (I := I) (M := M) (G.metric s))
            (f s) hf x -
          (1 / (2 * s)) • metricTensor0S (I := I) (G.metric s) x)
    WEntropyHasFirstVariationAt
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun r : Real => r) R q f s
      (-2 * s *
        ∫ x, perelmanDensity n s (f s) x * Sq x
          ∂(volumeMeasureFamily (I := I) (M := M) G s)) := by
  classical
  dsimp only
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
  let q : Real -> M -> Real := fun r x =>
    (G.metric r).inner x
      (gradientFun (I := I) (G.metric r) (f r) x)
      (gradientFun (I := I) (G.metric r) (f r) x)
  have hf : ContMDiff I 𝓘(Real, Real) ∞ (f s) := by
    simpa only [f] using
      potential_slice (I := I) Dr G
        (fun r x =>
          (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x)
        u n hu hs hspos (hpos s ⟨hs, hspos⟩)
  let ft : M -> Real := fun x =>
    laplacianAt (I := I) G s (f s) x - q s x + R s x -
      (n : Real) / (2 * s)
  let Rt : M -> Real := fun x =>
    -(laplacianAt (I := I) G s (R s) x +
      2 * normSq0S (I := I) (G.metric s) x 2 (S.ricci (T - s) x))
  let qt : M -> Real := fun x =>
    (-2 : Real) * S.ricciAt (T - s) x
        (vec2
          (gradientFun (I := I) (G.metric s) (f s) x)
          (gradientFun (I := I) (G.metric s) (f s) x)) +
      2 * (G.metric s).inner x
        (gradientFun (I := I) (G.metric s) ft x)
        (gradientFun (I := I) (G.metric s) (f s) x)
  let μ := volumeMeasureFamily (I := I) (M := M) G s
  have hraw :
      WEntropyHasFirstVariationAt
        (volumeMeasureFamily (I := I) (M := M) G)
        n (fun r : Real => r) R q f s
        (∫ x,
          wEntropyWeightedIntegralVariationIntegrand n s 1
            (f s) ft (fun y => 2 * R s y)
            (wEntropyBracket n s (R s) (q s) (f s))
            (wEntropyBracketVariation s 1 (R s) Rt (q s) qt ft) x ∂μ) := by
    simpa only [G, f, R, q, ft, Rt, qt, μ] using
      w_rev_hasDerivAt (I := I) S hS T n u hu hpos hs hspos hTs
  let g := G.metric s
  let R0 : M -> Real := metricScalarAt (I := I) (M := M) g
  let q0 : M -> Real := fun x =>
    g.inner x (gradientFun (I := I) g (f s) x)
      (gradientFun (I := I) g (f s) x)
  let L0 : M -> Real := ΔG (I := I) g ⟨_, hf⟩
  let ft0 : M -> Real := fun x =>
    L0 x - q0 x + R0 x - (n : Real) / (2 * s)
  let Rt0 : M -> Real := fun x =>
    -(ΔG (I := I) g ⟨_, (metricScalar_smooth (I := I) (M := M) g)⟩ x +
      2 * normSq0S (I := I) g x 2
        (metricRicciAt (I := I) (M := M) g x))
  let qt0 : M -> Real := fun x =>
    (-2 : Real) * metricRicciAt (I := I) (M := M) g x
        (vec2 (I := I) (gradientFun (I := I) g (f s) x)
          (gradientFun (I := I) g (f s) x)) +
      2 * g.inner x (gradientFun (I := I) g ft0 x)
        (gradientFun (I := I) g (f s) x)
  let A0 : M -> Real := fun x =>
    R0 x + q0 x + s * (Rt0 x + qt0 x) + ft0 x +
      (s * (R0 x + q0 x) + f s x - (n : Real)) *
        (-((n : Real) / (2 * s)) - ft0 x + R0 x)
  let Sq : M -> Real := fun x =>
    normSq0S (I := I) g x 2
      (metricRicciAt (I := I) (M := M) g x +
        hessianSec (I := I) (metricCov (I := I) (M := M) g)
          (metricCov_smooth (I := I) (M := M) g) (f s) hf x -
        (1 / (2 * s)) • metricTensor0S (I := I) g x)
  let μw := expNegPotentialWeightedMeasure μ (f s)
  have hconn : G.connection s = LeviCivita (I := I) g := by
    rfl
  have hR : ContMDiff I 𝓘(Real, Real) ∞ (R s) := by
    change ContMDiff I 𝓘(Real, Real) ∞
      (metricScalarAt (I := I) (M := M) g)
    exact metricScalar_smooth (I := I) (M := M) g
  have hLf (x : M) :
      laplacianAt (I := I) G s (f s) x = ΔG (I := I) g ⟨_, hf⟩ x := by
    exact laplacianAt_eq_delta (I := I) G s hf hconn x
  have hLR (x : M) :
      laplacianAt (I := I) G s (R s) x = ΔG (I := I) g ⟨_, hR⟩ x := by
    exact laplacianAt_eq_delta (I := I) G s hR hconn x
  have hric (x : M) :
      S.ricci (T - s) x = metricRicciAt (I := I) (M := M) g x := by
    calc
      S.ricci (T - s) x = S.ricciAt (T - s) x := by
        simpa only [SolutionOn.ricci, SolutionOn.ricciAt] using
          SolutionFamily.ricci_apply S.base (T - s) x
      _ = metricRicciAt (I := I) (M := M) g x := by rfl
  have hricAt (x : M) :
      S.ricciAt (T - s) x = metricRicciAt (I := I) (M := M) g x := by
    rfl
  have hREq : R s = R0 := by
    rfl
  have hqEq : q s = q0 := by
    rfl
  have hftEq : ft = ft0 := by
    funext x
    dsimp only [ft, ft0, L0]
    rw [hLf x, hREq, hqEq]
  have hRproof :
      hR = metricScalar_smooth (I := I) (M := M) g :=
    Subsingleton.elim _ _
  have hRtEq : Rt = Rt0 := by
    funext x
    dsimp only [Rt, Rt0, g]
    rw [hLR x, hric x, hRproof]
    rfl
  have hqtEq : qt = qt0 := by
    funext x
    dsimp only [qt, qt0]
    rw [hftEq, hricAt x]
  have hA (x : M) :
      R s x + q s x + s * (Rt x + qt x) + ft x +
          (s * (R s x + q s x) + f s x - (n : Real)) *
            (-((n : Real) / (2 * s)) - ft x + R s x) = A0 x := by
    rw [hREq, hqEq, hRtEq, hqtEq, hftEq]
  have hmeas :
      AEMeasurable
        (fun x => ENNReal.ofReal (expNegPotentialDensity (f s) x)) μ :=
    (ENNReal.continuous_ofReal.comp
      (expNegPotentialDensity_contMDiff (I := I) hf).continuous).aemeasurable
  have hperel (a : M -> Real) :
      (∫ x, perelmanDensity n s (f s) x * a x ∂μ) =
        perelmanDensityPrefactor n s * ∫ x, a x ∂μw := by
    rw [expNegPotentialWeightedMeasure_integral_eq_base μ (f s) a hmeas]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [perelmanDensity, expNegPotentialDensity]
    ring
  have hsquare :
      (∫ x, A0 x ∂μw) = -2 * s * ∫ x, Sq x ∂μw := by
    simpa only [A0, R0, q0, L0, ft0, Rt0, qt0, Sq, g, μw, μ, n,
      volumeMeasureFamily, metricFamilyForMeasure, riemannianMeasureFamily] using
      weighted_w_square (I := I) g hf hspos
  refine hraw.congr_deriv ?_
  calc
    (∫ x,
        wEntropyWeightedIntegralVariationIntegrand n s 1
          (f s) ft (fun y => 2 * R s y)
          (wEntropyBracket n s (R s) (q s) (f s))
          (wEntropyBracketVariation s 1 (R s) Rt (q s) qt ft) x ∂μ) =
        ∫ x, perelmanDensity n s (f s) x * A0 x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← hA x]
      simp only [wEntropyWeightedIntegralVariationIntegrand,
        wEntropyWeightedMeasureVariationFactor, wEntropyBracketVariation,
        wEntropyBracket]
      ring
    _ = perelmanDensityPrefactor n s * ∫ x, A0 x ∂μw := hperel A0
    _ = perelmanDensityPrefactor n s *
          (-2 * s * ∫ x, Sq x ∂μw) := by rw [hsquare]
    _ = -2 * s *
          ∫ x, perelmanDensity n s (f s) x * Sq x ∂μ := by
      rw [hperel Sq]
      ring

theorem w_rev_deriv_nonpos
    [I.Boundaryless] [CompactSpace M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) :
    let n := Module.finrank Real E
    let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    wEntropyFirstVariation
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun r : Real => r) R q f s ≤ 0 := by
  classical
  dsimp only
  rw [wEntropyFirstVariation_eq_of_hasFirstVariationAt
    (w_rev_square (I := I) S hS T u hu hpos hs hspos hTs)]
  refine mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hspos.le) ?_
  exact integral_nonneg fun x =>
    mul_nonneg
      (by
        unfold perelmanDensity perelmanDensityPrefactor
        exact mul_nonneg
          (Real.rpow_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num) Real.pi_pos.le)
              hspos.le) _)
          (Real.exp_pos _).le)
      (normSq0S_nonneg (I := I) _ x 2 _)

private theorem le_zero_of_right
    {W : Real → Real} {b : Real} (hb : 0 < b)
    (hcont : ContinuousOn W (Set.Icc (0 : Real) b))
    (hanti : AntitoneOn W (Set.Ioc (0 : Real) b)) :
    ∀ s ∈ Set.Icc (0 : Real) b, W s ≤ W 0 := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · exact le_rfl
  have hW0 : Tendsto W (𝓝[>] (0 : Real)) (𝓝 (W 0)) :=
    (hcont 0 ⟨le_rfl, hb.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hb)
  apply ge_of_tendsto hW0
  filter_upwards [Ioc_mem_nhdsGT hspos] with r hr
  exact hanti ⟨hr.1, hr.2.trans hs.2⟩ ⟨hspos, hs.2⟩ hr.2

theorem gallim_w_cont
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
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
      S T tau u0 V phi ulim)
    {a : Real} (ha : 0 < a)
    (hpos : ∀ q ∈ Set.Icc (0 : Real) tau, ∀ x : M,
      0 < scalarSpecSum (I := I) (M := M)
        (S.family.metric (T : Real)) (fun i s => ulim s i) q x) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ContinuousOn
        (fun q : Real =>
          let n := Module.finrank Real E
          let G := reverseFamily (I := I) (M := M)
            (flowG (I := I) S) (T : Real)
          let u : Real → M → Real := fun s x =>
            scalarSpecSum (I := I) (M := M)
              (S.family.metric (T : Real)) (fun i r => ulim r i) s x
          let f : Real → M → Real := fun s =>
            perelmanPotential n (a + s) (u s)
          let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
          let Q : Real → M → Real := fun s x =>
            (G.metric s).inner x
              (gradientFun (I := I) (G.metric s) (f s) x)
              (gradientFun (I := I) (G.metric s) (f s) x)
          wFunctional (volumeMeasureFamily (I := I) (M := M) G q)
            n (a + q) (R q) (Q q) (f q))
        (Set.Icc (0 : Real) tau') := by
  classical
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) (T : Real)
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun i r => ulim r i) s x
  let f : Real → M → Real := fun s => perelmanPotential n (a + s) (u s)
  let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
  let dU : Real → M → Real := fun s x =>
    (G.metric s).inner x
      (gradientFun (I := I) (G.metric s) (u s) x)
      (gradientFun (I := I) (G.metric s) (u s) x)
  let Q : Real → M → Real := fun s x =>
    (G.metric s).inner x
      (gradientFun (I := I) (G.metric s) (f s) x)
      (gradientFun (I := I) (G.metric s) (f s) x)
  let Qbase : Real → M → Real := fun s x => (u s x ^ 2)⁻¹ * dU s x
  let Wpath : Real → Real := fun s =>
    wFunctional (volumeMeasureFamily (I := I) (M := M) G s)
      n (a + s) (R s) (Q s) (f s)
  obtain ⟨tauG, htauG, _htauG_tau, hgrad⟩ :=
    galerkinLim_grad_cont (I := I) (M := M) hS hτ hlim
  obtain ⟨tauH, htauH, _htauH_tau, hheat⟩ :=
    heatpot_of_gallim (I := I) (M := M) hS hτ hlim
  let Wr : Set Real := (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hWro : IsOpen Wr :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have h0Wr : (0 : Real) ∈ Wr := by
    change (T : Real) - 0 ∈ D.regular
    simpa only [sub_zero] using T.2
  obtain ⟨l, w, h0lw, hlw⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hWro.mem_nhds h0Wr)
  let tau' : Real := min tauG (min tauH (min tau (w / 2)))
  have htau' : 0 < tau' := by
    dsimp only [tau']
    exact lt_min htauG (lt_min htauH (lt_min hτ (half_pos h0lw.2)))
  have htau'_G : tau' ≤ tauG := min_le_left _ _
  have htau'_H : tau' ≤ tauH :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htau'_tau : tau' ≤ tau :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tau') D.regular := by
    intro r hr
    apply hlw
    refine ⟨h0lw.1.trans_le hr.1, ?_⟩
    exact lt_of_le_of_lt
      (hr.2.trans ((min_le_right tauG (min tauH (min tau (w / 2)))).trans
        ((min_le_right tauH (min tau (w / 2))).trans
          (min_le_right tau (w / 2)))))
      (half_lt_self h0lw.2)
  let K : Set (Real × M) := Set.Icc (0 : Real) tau' ×ˢ (Set.univ : Set M)
  have hKtau : K ⊆ Set.Icc (0 : Real) tau ×ˢ (Set.univ : Set M) := by
    rintro ⟨s, x⟩ hsx
    exact ⟨⟨hsx.1.1, hsx.1.2.trans htau'_tau⟩, hsx.2⟩
  have hKtauG : K ⊆ Set.Icc (0 : Real) tauG ×ˢ (Set.univ : Set M) := by
    rintro ⟨s, x⟩ hsx
    exact ⟨⟨hsx.1.1, hsx.1.2.trans htau'_G⟩, hsx.2⟩
  have hu : ContinuousOn (fun p : Real × M => u p.1 p.2) K := by
    simpa only [u, K] using
      (galerkinLim_joint_cont (I := I) (M := M) hτ hlim).mono hKtau
  have hdU : ContinuousOn (fun p : Real × M => dU p.1 p.2) K := by
    simpa only [dU, G, u, K] using hgrad.mono hKtauG
  have hgram (x₀ : M) (i j : Fin (Module.finrank Real E)) :
      ContinuousOn
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) x₀ p.2 i j)
        (Set.Icc (0 : Real) tau' ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    simpa only [G] using
      (revGram_smooth (I := I) (M := M) (S := S) hS (T : Real)
        hmap x₀ i j).continuousOn
  have hrev : ContMDiff (𝓘(Real, Real).prod I)
      (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M => ((T : Real) - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hR : ContinuousOn (fun p : Real × M => R p.1 p.2) K := by
    have hRs := (scalar_joint (I := I) S hS).comp hrev.contMDiffOn
      (fun (p : Real × M) (hp : p ∈ K) =>
        ⟨hmap hp.1, Set.mem_univ p.2⟩)
    simpa only [R, K, Function.comp_def] using hRs.continuousOn
  have hscale : ContinuousOn (fun p : Real × M => a + p.1) K :=
    continuousOn_const.add continuousOn_fst
  have hscale_pos (p : Real × M) (hp : p ∈ K) : 0 < a + p.1 :=
    add_pos_of_pos_of_nonneg ha hp.1.1
  have hpref : ContinuousOn
      (fun p : Real × M => perelmanDensityPrefactor n (a + p.1)) K := by
    unfold perelmanDensityPrefactor
    exact ((continuousOn_const.mul continuousOn_const).mul hscale).rpow_const
      (fun p hp => Or.inl (mul_ne_zero (mul_ne_zero (by norm_num : (4 : Real) ≠ 0) Real.pi_ne_zero)
        (hscale_pos p hp).ne'))
  have hf : ContinuousOn (fun p : Real × M => f p.1 p.2) K := by
    unfold f perelmanPotential
    exact (hu.div hpref (fun p hp =>
      (prefactor_pos n (hscale_pos p hp)).ne')).log (fun p hp =>
        div_ne_zero (hpos p.1 (hKtau hp).1 p.2).ne'
          (prefactor_pos n (hscale_pos p hp)).ne') |>.neg
  have hQbase : ContinuousOn (fun p : Real × M => Qbase p.1 p.2) K := by
    exact ((hu.pow 2).inv₀ (fun p hp => pow_ne_zero 2
      (hpos p.1 (hKtau hp).1 p.2).ne')).mul hdU
  have hn : ContinuousOn (fun _ : Real × M => (n : Real)) K :=
    continuousOn_const
  let baseInt : Real → M → Real := fun s x =>
    u s x * wEntropyBracket n (a + s) (R s) (Qbase s) (f s) x
  have hbaseInt : ContinuousOn (fun p : Real × M => baseInt p.1 p.2) K := by
    dsimp only [baseInt, wEntropyBracket]
    exact hu.mul (((hscale.mul (hR.add hQbase)).add hf).sub hn)
  have hWbase (s : Real) (hs : s ∈ Set.Icc (0 : Real) tau') :
      Wpath s = ∫ x, baseInt s x
        ∂(volumeMeasureFamily (I := I) (M := M) G s) := by
    have hsTau : s ∈ Set.Icc (0 : Real) tau :=
      ⟨hs.1, hs.2.trans htau'_tau⟩
    have hsH : s ∈ Set.Icc (0 : Real) tauH :=
      ⟨hs.1, hs.2.trans htau'_H⟩
    have husmooth := hheat.sliceSmooth s hsH
    have hspos : 0 < a + s := add_pos_of_pos_of_nonneg ha hs.1
    have hdensity := density_potential n (u s) hspos (hpos s hsTau)
    have humeas : AEMeasurable
        (fun x : M => ENNReal.ofReal (perelmanDensity n (a + s) (f s) x))
        (volumeMeasureFamily (I := I) (M := M) G s) := by
      rw [show perelmanDensity n (a + s) (f s) = u s by
        simpa only [f] using hdensity]
      exact (ENNReal.continuous_ofReal.comp husmooth.continuous).aemeasurable
    rw [show Wpath s = wFunctional
      (volumeMeasureFamily (I := I) (M := M) G s) n (a + s)
        (R s) (Q s) (f s) by rfl]
    rw [wFunctional_base _ _ _ _ _ _ hspos.le humeas]
    apply integral_congr_ae
    filter_upwards with x
    rw [show perelmanDensity n (a + s) (f s) x = u s x by
      simpa only [f] using congrFun hdensity x]
    have hQeq : Q s = Qbase s := by
      funext y
      simpa only [Q, Qbase, dU, f] using
        potential_grad_sq (I := I) (G.metric s) n husmooth
          (hpos s hsTau) hspos y
    rw [hQeq]
  have hIntegral : ContinuousOn
      (fun s : Real => ∫ x, baseInt s x
        ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (Set.Icc (0 : Real) tau') := by
    simpa only [volumeMeasureFamily, metricFamilyForMeasure, K] using
      integral_family_cont (I := I) (M := M) isCompact_Icc hgram hbaseInt
  refine ⟨tau', htau', htau'_tau, ?_⟩
  simpa only [Wpath, n, G, u, f, R, Q] using
    hIntegral.congr hWbase

theorem w_rev_antitone
    [I.Boundaryless] [CompactSpace M]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (u : Real -> M -> Real)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S (T - r) : M -> Real) x) u)
    (hpos : ∀ r : Real, r ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ x : M, 0 < u r x)
    {a b : Real} (ha : 0 < a)
    (hDr : Set.Icc a b ⊆ Dr.regular)
    (hD : ∀ r ∈ Set.Icc a b, T - r ∈ D.regular) :
    let n := Module.finrank Real E
    let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
    let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
    let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
    let q : Real -> M -> Real := fun r x =>
      (G.metric r).inner x
        (gradientFun (I := I) (G.metric r) (f r) x)
        (gradientFun (I := I) (G.metric r) (f r) x)
    AntitoneOn
      (wFunctionalAlong
        (volumeMeasureFamily (I := I) (M := M) G)
        n (fun r : Real => r) R q f)
      (Set.Icc a b) := by
  classical
  dsimp only
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let R : Real -> M -> Real := fun r x => S.scalar (T - r) x
  let q : Real -> M -> Real := fun r x =>
    (G.metric r).inner x
      (gradientFun (I := I) (G.metric r) (f r) x)
      (gradientFun (I := I) (G.metric r) (f r) x)
  let W : Real -> Real :=
    wFunctionalAlong
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun r : Real => r) R q f
  change AntitoneOn W (Set.Icc a b)
  have hrpos (r : Real) (hr : r ∈ Set.Icc a b) : 0 < r :=
    lt_of_lt_of_le ha hr.1
  have hcont : ContinuousOn W (Set.Icc a b) := by
    intro r hr
    have hsq := w_rev_square (I := I) S hS T u hu hpos
      (s := r) (hDr hr) (hrpos r hr) (hD r hr)
    change HasDerivAt W _ r at hsq
    exact hsq.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn Real W (interior (Set.Icc a b)) := by
    intro r hr
    have hrI : r ∈ Set.Icc a b := interior_subset hr
    have hsq := w_rev_square (I := I) S hS T u hu hpos
      (s := r) (hDr hrI) (hrpos r hrI) (hD r hrI)
    change HasDerivAt W _ r at hsq
    exact hsq.differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff ?_
  intro r hr
  have hrI : r ∈ Set.Icc a b := interior_subset hr
  change
    wEntropyFirstVariation
      (volumeMeasureFamily (I := I) (M := M) G)
      n (fun z : Real => z) R q f r ≤ 0
  exact w_rev_deriv_nonpos (I := I) S hS T u hu hpos
    (s := r) (hDr hrI) (hrpos r hrI) (hD r hrI)

theorem gallim_w_le
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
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
      S T tau u0 V phi ulim)
    {a : Real} (ha : 0 < a)
    (hpos : ∀ q ∈ Set.Icc (0 : Real) tau, ∀ x : M,
      0 < scalarSpecSum (I := I) (M := M)
        (S.family.metric (T : Real)) (fun i s => ulim s i) q x) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ q ∈ Set.Icc (0 : Real) tau',
        (let n := Module.finrank Real E
         let G := reverseFamily (I := I) (M := M)
           (flowG (I := I) S) (T : Real)
         let u : Real → M → Real := fun s x =>
           scalarSpecSum (I := I) (M := M)
             (S.family.metric (T : Real)) (fun i r => ulim r i) s x
         let f : Real → M → Real := fun s =>
           perelmanPotential n (a + s) (u s)
         let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
         let Q : Real → M → Real := fun s x =>
           (G.metric s).inner x
             (gradientFun (I := I) (G.metric s) (f s) x)
             (gradientFun (I := I) (G.metric s) (f s) x)
         wFunctional (volumeMeasureFamily (I := I) (M := M) G q)
           n (a + q) (R q) (Q q) (f q)) ≤
        (let n := Module.finrank Real E
         let G := reverseFamily (I := I) (M := M)
           (flowG (I := I) S) (T : Real)
         let u : Real → M → Real := fun s x =>
           scalarSpecSum (I := I) (M := M)
             (S.family.metric (T : Real)) (fun i r => ulim r i) s x
         let f : Real → M → Real := fun s =>
           perelmanPotential n (a + s) (u s)
         let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
         let Q : Real → M → Real := fun s x =>
           (G.metric s).inner x
             (gradientFun (I := I) (G.metric s) (f s) x)
             (gradientFun (I := I) (G.metric s) (f s) x)
         wFunctional (volumeMeasureFamily (I := I) (M := M) G 0)
           n a (R 0) (Q 0) (f 0)) := by
  classical
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) (T : Real)
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun i r => ulim r i) s x
  let f : Real → M → Real := fun s => perelmanPotential n (a + s) (u s)
  let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
  let Q : Real → M → Real := fun s x =>
    (G.metric s).inner x
      (gradientFun (I := I) (G.metric s) (f s) x)
      (gradientFun (I := I) (G.metric s) (f s) x)
  let W : Real → Real := fun s =>
    wFunctional (volumeMeasureFamily (I := I) (M := M) G s)
      n (a + s) (R s) (Q s) (f s)
  obtain ⟨tauC, htauC, _htauC_tau, hcontC⟩ :=
    gallim_w_cont (I := I) (M := M) hS hτ hlim ha hpos
  obtain ⟨tauH, htauH, htauH_tau, hheat⟩ :=
    heatpot_of_gallim (I := I) (M := M) hS hτ hlim
  let Wr : Set Real := (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hWro : IsOpen Wr :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have h0Wr : (0 : Real) ∈ Wr := by
    change (T : Real) - 0 ∈ D.regular
    simpa only [sub_zero] using T.2
  obtain ⟨l, w, h0lw, hlw⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hWro.mem_nhds h0Wr)
  let rho : Real := min tauC (min tauH (min tau (w / 2)))
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min htauC (lt_min htauH (lt_min hτ (half_pos h0lw.2)))
  let tau' : Real := rho / 2
  have htau' : 0 < tau' := by
    exact half_pos hrho
  have htau'_rho : tau' < rho := by
    exact half_lt_self hrho
  have htau'_C : tau' ≤ tauC :=
    htau'_rho.le.trans (min_le_left _ _)
  have htau'_H : tau' < tauH :=
    htau'_rho.trans_le ((min_le_right tauC _).trans (min_le_left _ _))
  have htau'_tau : tau' ≤ tau :=
    htau'_rho.le.trans ((min_le_right tauC _).trans
      ((min_le_right tauH _).trans (min_le_left _ _)))
  have hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tau') D.regular := by
    intro r hr
    apply hlw
    refine ⟨h0lw.1.trans_le hr.1, ?_⟩
    have hrw : r ≤ w / 2 :=
      hr.2.trans (htau'_rho.le.trans ((min_le_right tauC _).trans
        ((min_le_right tauH _).trans (min_le_right tau (w / 2)))))
    exact lt_of_le_of_lt hrw (half_lt_self h0lw.2)
  have hcont : ContinuousOn W (Set.Icc (0 : Real) tau') := by
    simpa only [W, n, G, u, f, R, Q] using
      hcontC.mono (Set.Icc_subset_Icc_right htau'_C)
  let Dr := RealTimeInterval.closed 0 tauH htauH.le
  let uShift : Real → M → Real := fun r x => u (r - a) x
  have hheatShift :
      DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
        (Dr.timeShift (-a))
        (reverseFamily (I := I) (M := M) (flowG (I := I) S) ((T : Real) + a))
        (fun r x =>
          (conjCoeff (I := I) (M := M) S ((T : Real) + a - r) : M → Real) x)
        uShift := by
    have hraw := heat_pot_add (I := I) (M := M) Dr
      (flowG (I := I) S)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
      u (T : Real) a hheat
    have hcoeff :
        (fun r x =>
          (conjCoeff (I := I) (M := M) S ((T : Real) - (r - a)) : M → Real) x) =
        fun r x =>
          (conjCoeff (I := I) (M := M) S ((T : Real) + a - r) : M → Real) x := by
      funext r x
      congr 2
      ring
    rw [hcoeff] at hraw
    simpa only [uShift] using hraw
  have hposShift : ∀ r : Real,
      r ∈ (Dr.timeShift (-a)).regular ∩ Set.Ioi (0 : Real) →
      ∀ x : M, 0 < uShift r x := by
    intro r hr x
    have hrOld : r - a ∈ Set.Ioo (0 : Real) tauH := by
      simpa only [Dr, RealTimeInterval.timeShift_regular, Set.mem_ofPred_eq,
        RealTimeInterval.closed, sub_eq_add_neg] using hr.1
    exact hpos (r - a)
      ⟨hrOld.1.le, hrOld.2.le.trans htauH_tau⟩ x
  let GShift := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) ((T : Real) + a)
  let fShift : Real → M → Real := fun r =>
    perelmanPotential n r (uShift r)
  let RShift : Real → M → Real := fun r x =>
    S.scalar ((T : Real) + a - r) x
  let QShift : Real → M → Real := fun r x =>
    (GShift.metric r).inner x
      (gradientFun (I := I) (GShift.metric r) (fShift r) x)
      (gradientFun (I := I) (GShift.metric r) (fShift r) x)
  let WShift : Real → Real :=
    wFunctionalAlong
      (volumeMeasureFamily (I := I) (M := M) GShift)
      n (fun r : Real => r) RShift QShift fShift
  have hWShift (q : Real) : WShift (a + q) = W q := by
    have hmetric : GShift.metric (a + q) = G.metric q := by
      change S.family.metric ((T : Real) + a - (a + q)) =
        S.family.metric ((T : Real) - q)
      rw [show (T : Real) + a - (a + q) = (T : Real) - q by ring]
    have huq : uShift (a + q) = u q := by
      funext x
      simp only [uShift, add_sub_cancel_left]
    have hfq : fShift (a + q) = f q := by
      dsimp only [fShift, f]
      rw [huq]
    have hRq : RShift (a + q) = R q := by
      funext x
      change S.scalar ((T : Real) + a - (a + q)) x =
        S.scalar ((T : Real) - q) x
      rw [show (T : Real) + a - (a + q) = (T : Real) - q by ring]
    have hQq : QShift (a + q) = Q q := by
      funext x
      dsimp only [QShift, Q]
      rw [hmetric, hfq]
    have hmu :
        volumeMeasureFamily (I := I) (M := M) GShift (a + q) =
          volumeMeasureFamily (I := I) (M := M) G q := by
      change riemannianVolumeMeasure (I := I) (M := M) (GShift.metric (a + q)) =
        riemannianVolumeMeasure (I := I) (M := M) (G.metric q)
      rw [hmetric]
    dsimp only [WShift, wFunctionalAlong]
    rw [hmu, hRq, hQq, hfq]
  have hanti : AntitoneOn W (Set.Ioc (0 : Real) tau') := by
    intro r hr s hs hrs
    have hDr : Set.Icc (a + r) (a + s) ⊆ (Dr.timeShift (-a)).regular := by
      intro z hz
      change z - a ∈ Set.Ioo (0 : Real) tauH
      constructor
      · rw [sub_pos]
        exact (lt_add_of_pos_right a hr.1).trans_le hz.1
      · have hsH : s < tauH := hs.2.trans_lt htau'_H
        linarith [hz.2]
    have hD : ∀ z ∈ Set.Icc (a + r) (a + s),
        (T : Real) + a - z ∈ D.regular := by
      intro z hz
      have hz' : z - a ∈ Set.Icc (0 : Real) tau' := by
        constructor
        · linarith [hr.1, hz.1]
        · linarith [hz.2, hs.2]
      rw [show (T : Real) + a - z = (T : Real) - (z - a) by ring]
      exact hmap hz'
    have hmono : AntitoneOn WShift (Set.Icc (a + r) (a + s)) := by
      simpa only [WShift, GShift, fShift, RShift, QShift] using
        w_rev_antitone (I := I) S hS ((T : Real) + a)
          uShift hheatShift hposShift (add_pos ha hr.1) hDr hD
    have hleft : a + r ∈ Set.Icc (a + r) (a + s) :=
      ⟨le_rfl, add_le_add_right hrs a⟩
    have hright : a + s ∈ Set.Icc (a + r) (a + s) :=
      ⟨add_le_add_right hrs a, le_rfl⟩
    have hle := hmono hleft hright (add_le_add_right hrs a)
    rw [hWShift s, hWShift r] at hle
    exact hle
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro q hq
  simpa only [W, n, G, u, f, R, Q, add_zero] using
    le_zero_of_right htau' hcont hanti q hq

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Monotonicity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/WSpan.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem gallim_w_lt
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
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
      S T tau u0 V phi ulim)
    (hpot : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 tau hτ.le)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real))
      (fun s x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - s) : M → Real) x)
      (fun s x =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i r => ulim r i) s x))
    (hreg : ∀ s ∈ Set.Icc (0 : Real) tau,
      (T : Real) - s ∈ D.regular)
    {a : Real} (ha : 0 < a)
    (hpos : ∀ q ∈ Set.Icc (0 : Real) tau, ∀ x : M,
      0 < scalarSpecSum (I := I) (M := M)
        (S.family.metric (T : Real)) (fun i s => ulim s i) q x) :
    ∀ q ∈ Set.Ico (0 : Real) tau,
      (let n := Module.finrank Real E
       let G := reverseFamily (I := I) (M := M)
         (flowG (I := I) S) (T : Real)
       let u : Real → M → Real := fun s x =>
         scalarSpecSum (I := I) (M := M)
           (S.family.metric (T : Real)) (fun i r => ulim r i) s x
       let f : Real → M → Real := fun s =>
         perelmanPotential n (a + s) (u s)
       let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
       let Q : Real → M → Real := fun s x =>
         (G.metric s).inner x
           (gradientFun (I := I) (G.metric s) (f s) x)
           (gradientFun (I := I) (G.metric s) (f s) x)
       wFunctional (volumeMeasureFamily (I := I) (M := M) G q)
         n (a + q) (R q) (Q q) (f q)) ≤
      (let n := Module.finrank Real E
       let G := reverseFamily (I := I) (M := M)
         (flowG (I := I) S) (T : Real)
       let u : Real → M → Real := fun s x =>
         scalarSpecSum (I := I) (M := M)
           (S.family.metric (T : Real)) (fun i r => ulim r i) s x
       let f : Real → M → Real := fun s =>
         perelmanPotential n (a + s) (u s)
       let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
       let Q : Real → M → Real := fun s x =>
         (G.metric s).inner x
           (gradientFun (I := I) (G.metric s) (f s) x)
           (gradientFun (I := I) (G.metric s) (f s) x)
       wFunctional (volumeMeasureFamily (I := I) (M := M) G 0)
         n a (R 0) (Q 0) (f 0)) := by
  classical
  let n := Module.finrank Real E
  let G := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) (T : Real)
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
      (fun i r => ulim r i) s x
  let f : Real → M → Real := fun s => perelmanPotential n (a + s) (u s)
  let R : Real → M → Real := fun s x => S.scalar ((T : Real) - s) x
  let Q : Real → M → Real := fun s x =>
    (G.metric s).inner x
      (gradientFun (I := I) (G.metric s) (f s) x)
      (gradientFun (I := I) (G.metric s) (f s) x)
  let W : Real → Real := fun s =>
    wFunctional (volumeMeasureFamily (I := I) (M := M) G s)
      n (a + s) (R s) (Q s) (f s)
  obtain ⟨tauC, htauC, _htauC_tau, hcontC⟩ :=
    gallim_w_cont (I := I) (M := M) hS hτ hlim ha hpos
  have hW0 : Tendsto W (𝓝[>] (0 : Real)) (𝓝 (W 0)) := by
    change ContinuousWithinAt W (Set.Ioi 0) 0
    have hcont0 := hcontC 0 ⟨le_rfl, htauC.le⟩
    simpa only [W, n, G, u, f, R, Q] using
      hcont0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT htauC)
  let Dr := RealTimeInterval.closed 0 tau hτ.le
  let uShift : Real → M → Real := fun r x => u (r - a) x
  have hheatShift :
      DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
        (Dr.timeShift (-a))
        (reverseFamily (I := I) (M := M) (flowG (I := I) S)
          ((T : Real) + a))
        (fun r x =>
          (conjCoeff (I := I) (M := M) S
            ((T : Real) + a - r) : M → Real) x)
        uShift := by
    have hraw := heat_pot_add (I := I) (M := M) Dr
      (flowG (I := I) S)
      (fun r x =>
        (conjCoeff (I := I) (M := M) S ((T : Real) - r) : M → Real) x)
      u (T : Real) a hpot
    have hcoeff :
        (fun r x =>
          (conjCoeff (I := I) (M := M) S
            ((T : Real) - (r - a)) : M → Real) x) =
        fun r x =>
          (conjCoeff (I := I) (M := M) S
            ((T : Real) + a - r) : M → Real) x := by
      funext r x
      congr 2
      ring
    rw [hcoeff] at hraw
    simpa only [uShift] using hraw
  have hposShift : ∀ r : Real,
      r ∈ (Dr.timeShift (-a)).regular ∩ Set.Ioi (0 : Real) →
      ∀ x : M, 0 < uShift r x := by
    intro r hr x
    have hrOld : r - a ∈ Set.Ioo (0 : Real) tau := by
      simpa only [Dr, RealTimeInterval.timeShift_regular, Set.mem_ofPred_eq,
        RealTimeInterval.closed, sub_eq_add_neg] using hr.1
    exact hpos (r - a) ⟨hrOld.1.le, hrOld.2.le⟩ x
  let GShift := reverseFamily (I := I) (M := M)
    (flowG (I := I) S) ((T : Real) + a)
  let fShift : Real → M → Real := fun r =>
    perelmanPotential n r (uShift r)
  let RShift : Real → M → Real := fun r x =>
    S.scalar ((T : Real) + a - r) x
  let QShift : Real → M → Real := fun r x =>
    (GShift.metric r).inner x
      (gradientFun (I := I) (GShift.metric r) (fShift r) x)
      (gradientFun (I := I) (GShift.metric r) (fShift r) x)
  let WShift : Real → Real :=
    wFunctionalAlong
      (volumeMeasureFamily (I := I) (M := M) GShift)
      n (fun r : Real => r) RShift QShift fShift
  have hWShift (q : Real) : WShift (a + q) = W q := by
    have hmetric : GShift.metric (a + q) = G.metric q := by
      change S.family.metric ((T : Real) + a - (a + q)) =
        S.family.metric ((T : Real) - q)
      rw [show (T : Real) + a - (a + q) = (T : Real) - q by ring]
    have huq : uShift (a + q) = u q := by
      funext x
      simp only [uShift, add_sub_cancel_left]
    have hfq : fShift (a + q) = f q := by
      dsimp only [fShift, f]
      rw [huq]
    have hRq : RShift (a + q) = R q := by
      funext x
      change S.scalar ((T : Real) + a - (a + q)) x =
        S.scalar ((T : Real) - q) x
      rw [show (T : Real) + a - (a + q) = (T : Real) - q by ring]
    have hQq : QShift (a + q) = Q q := by
      funext x
      dsimp only [QShift, Q]
      rw [hmetric, hfq]
    have hmu :
        volumeMeasureFamily (I := I) (M := M) GShift (a + q) =
          volumeMeasureFamily (I := I) (M := M) G q := by
      change riemannianVolumeMeasure (I := I) (M := M)
          (GShift.metric (a + q)) =
        riemannianVolumeMeasure (I := I) (M := M) (G.metric q)
      rw [hmetric]
    dsimp only [WShift, wFunctionalAlong]
    rw [hmu, hRq, hQq, hfq]
  have hanti : AntitoneOn W (Set.Ioo (0 : Real) tau) := by
    intro r hr s hs hrs
    have hDr : Set.Icc (a + r) (a + s) ⊆ (Dr.timeShift (-a)).regular := by
      intro z hz
      change z - a ∈ Set.Ioo (0 : Real) tau
      constructor
      · rw [sub_pos]
        exact (lt_add_of_pos_right a hr.1).trans_le hz.1
      · linarith [hz.2, hs.2]
    have hD : ∀ z ∈ Set.Icc (a + r) (a + s),
        (T : Real) + a - z ∈ D.regular := by
      intro z hz
      have hz' : z - a ∈ Set.Icc (0 : Real) tau := by
        constructor <;> linarith [hr.1, hs.2, hz.1, hz.2]
      rw [show (T : Real) + a - z = (T : Real) - (z - a) by ring]
      exact hreg (z - a) hz'
    have hmono : AntitoneOn WShift (Set.Icc (a + r) (a + s)) := by
      simpa only [WShift, GShift, fShift, RShift, QShift] using
        w_rev_antitone (I := I) S hS ((T : Real) + a)
          uShift hheatShift hposShift (add_pos ha hr.1) hDr hD
    have hleft : a + r ∈ Set.Icc (a + r) (a + s) :=
      ⟨le_rfl, add_le_add_right hrs a⟩
    have hright : a + s ∈ Set.Icc (a + r) (a + s) :=
      ⟨add_le_add_right hrs a, le_rfl⟩
    have hle := hmono hleft hright (add_le_add_right hrs a)
    rw [hWShift s, hWShift r] at hle
    exact hle
  intro q hq
  suffices hle : W q ≤ W 0 by
    simpa only [W, n, G, u, f, R, Q, add_zero] using hle
  by_cases hq0 : q = 0
  · subst q
    exact le_rfl
  · have hqpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
    have hqoo : q ∈ Set.Ioo (0 : Real) tau := ⟨hqpos, hq.2⟩
    apply ge_of_tendsto hW0
    filter_upwards [Ioc_mem_nhdsGT hqpos] with r hr
    exact hanti ⟨hr.1, hr.2.trans_lt hq.2⟩ hqoo hr.2

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/WSpan.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Critical/Span.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

theorem scalar_crit_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, 0 < h → h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ∃ Cmid : ℕ → Real, (∀ n, 0 ≤ Cmid n) ∧
            ∀ (n : ℕ) s, s ∈ Set.Icc (0 : Real) h →
              ∀ (F : Finset
                  (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
                    (I := I) (M := M) (S.family.metric (T : Real)) 0 0))
                (v : TensorHs (I := I) (M := M)
                  (S.family.metric (T : Real)) 0 0 0)
                (hv : (Function.support v.coeff).Finite),
                hv.toFinset ⊆ F →
                  2 * ∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                        (v.coeff i *
                          tensorL2Coeff (I := I) (M := M)
                            (tensorResolventL2_isCompactOperator
                              (I := I) (M := M)
                              (S.family.metric (T : Real)) 0 0)
                            (SmoothCcTensor.toL2
                              (scalarLapDiffCc (I := I)
                                  (S.family.metric (T : Real))
                                  (S.family.metric ((T : Real) - s))
                                  (tensorHsSmoothRepr (I := I) (M := M) v hv) +
                                scalarSmul (I := I) (M := M)
                                  (S.family.metric (T : Real)) 0 0
                                  (conjCoeff (I := I) (M := M) S
                                    ((T : Real) - s))
                                  (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                    ((23 : Real) / 12) *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i
                              ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2) +
                      Cmid n *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                            (v.coeff i) ^ 2) := by
  classical
  obtain ⟨ρ, hρ, hρone, hA2span⟩ :=
    cc_a2_span (I := I) (M := M) S.family.metric hS.smoothMetric hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨hreg, hA2⟩ := hA2span T hT h hh hhρ hleft
  let K : Set Real := Set.Icc (0 : Real) h
  let R : Set Real := {s : Real | (T : Real) - s ∈ D.regular}
  let ζ : Real → C^∞⟮I, M; Real⟯ := fun s ↦
    conjCoeff (I := I) (M := M) S ((T : Real) - s)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc
  have hKR : K ⊆ R := by
    intro s hs
    with_unfolding_all
      exact hreg s hs
  have hζ : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real ↦ (ζ p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ R) := by
    with_unfolding_all
      exact conjCoeff_rev (I := I) S hS T
  choose C2 hC2_nn hC2 using hA2
  choose C1 hC1_nn hC1 using fun n : ℕ ↦
    cc_a1_uniform (I := I) (M := M) (S.family.metric (T : Real)) ζ
      (R := R) (K := K) hK hKR hζ n
  refine ⟨hreg, fun n ↦ C2 n + C1 n,
    fun n ↦ add_nonneg (hC2_nn n) (hC1_nn n), ?_⟩
  intro n s hs F v hv hsub
  let U : SmoothCcTensor (S.family.metric (T : Real)) 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let A2 : SmoothCcTensor (S.family.metric (T : Real)) 0 0 :=
    scalarLapDiffCc (I := I) (S.family.metric (T : Real))
      (S.family.metric ((T : Real) - s)) U
  let A1 : SmoothCcTensor (S.family.metric (T : Real)) 0 0 :=
    scalarSmul (I := I) (M := M) (S.family.metric (T : Real)) 0 0
      (ζ s) U
  let L2 : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i * tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0)
        (SmoothCcTensor.toL2 A2) i)
  let L1 : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i * tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0)
        (SmoothCcTensor.toL2 A1) i)
  let L : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i * tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          (S.family.metric (T : Real)) 0 0)
        (SmoothCcTensor.toL2 (A2 + A1)) i)
  let Ehi : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i
      ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2
  let Elo : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i) ^ 2
  have h2 : 2 * L2 ≤ ((5 : Real) / 3) * Ehi + C2 n * Elo := by
    simpa only [L2, Ehi, Elo, A2, U] using hC2 n s hs F v hv hsub
  have h1 : 2 * L1 ≤ ((1 : Real) / 4) * Ehi + C1 n * Elo := by
    simpa only [L1, Ehi, Elo, A1, U, ζ, K] using
      hC1 n s hs F v hv hsub
  have htoL2 : SmoothCcTensor.toL2 (A2 + A1) =
      SmoothCcTensor.toL2 A2 + SmoothCcTensor.toL2 A1 := by
    exact map_add _ _ _
  have hsplit : L = L2 + L1 := by
    simp only [L, L2, L1]
    rw [htoL2]
    simp only [tensorL2Coeff_add, mul_add, Finset.sum_add_distrib]
  have htotal :
      2 * L ≤ ((23 : Real) / 12) * Ehi + (C2 n + C1 n) * Elo := by
    rw [hsplit]
    nlinarith [h2, h1]
  simpa only [L, Ehi, Elo, A2, A1, U, ζ] using htotal

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Critical/Span.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Span.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

theorem galerkin_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, ∀ _hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ∀ u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0,
            ∃ V : Nat → Real →
                TensorEigenIdx (I := I) (M := M)
                  (S.family.metric (T : Real)) 0 0 → Real,
            ∃ phi : Nat → Nat,
            ∃ ulim : Real → TensorEigenIdx (I := I) (M := M)
                (S.family.metric (T : Real)) 0 0 → Real,
              IsConjGalerkinSubseq (I := I) (M := M) S T h u0 V phi ulim := by
  classical
  obtain ⟨ρ2, hρ2, hρ2one, hA2⟩ :=
    lapA20_span (I := I) (M := M) S.family.metric hS.smoothMetric hab
  obtain ⟨ρc, hρc, hρcone, hcritSpan⟩ :=
    scalar_crit_span (I := I) (M := M) S hS hab
  let ρ : Real := min ρ2 ρc
  have hρ : 0 < ρ := lt_min hρ2 hρc
  have hρone : ρ ≤ 1 := (min_le_left ρ2 ρc).trans hρ2one
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  have hh2 : h ≤ ρ2 := hhρ.trans (min_le_left ρ2 ρc)
  have hhc : h ≤ ρc := hhρ.trans (min_le_right ρ2 ρc)
  obtain ⟨hreg, hcont2, _C2, _hbound2, hcore⟩ :=
    hA2 T hT h hh hh2 hleft
  obtain ⟨_hreg', Cmid, hCmid, hcrit⟩ :=
    hcritSpan T hT h hh hhc hleft
  obtain ⟨_C1, hcont1, _hbound1⟩ :=
    conjA1_on (I := I) (M := M) S hS T hreg
  let q : SmoothRiemannianMetric I M := S.family.metric (T : Real)
  let Inc : TensorHs (I := I) (M := M) q 0 0 2 →L[Real]
      TensorHs (I := I) (M := M) q 0 0 1 :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (show (1 : Real) ≤ 2 by norm_num)
  have hPot := hcont1.clm_comp
    (continuousOn_const : ContinuousOn (fun _ : Real => Inc) (Set.Icc 0 h))
  have hpert : ContinuousOn
      (fun s : Real ↦ scalarGalerkinPert (I := I) (M := M) S T s)
      (Set.Icc (0 : Real) h) := by
    change ContinuousOn (fun s : Real =>
      lapDiffA20 (I := I) (M := M) S.family.metric T s +
        (conjA1 (I := I) (M := M) S T s).comp Inc) (Set.Icc 0 h)
    exact hcont2.add hPot
  have hG : IsConjGalerkinTime (I := I) (M := M) S T ⟨h⟩ :=
    exists_galerkin_solution_on (I := I) (M := M) S T hh (hhρ.trans hρone) hpert
  have hbound := galerkin_bound_on (I := I) (M := M) S T hG
    Cmid hCmid hcrit hcore
  have hsub := galerkin_subseq_on (I := I) (M := M) S T hh hbound hpert
  exact ⟨hreg, hsub⟩

theorem gallim_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, ∀ hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
          ∀ u0 : SmoothCcTensor (S.family.metric (T : Real)) 0 0,
            ∃ V : Nat → Real →
                TensorEigenIdx (I := I) (M := M)
                  (S.family.metric (T : Real)) 0 0 → Real,
            ∃ phi : Nat → Nat,
            ∃ ulim : Real → TensorEigenIdx (I := I) (M := M)
                (S.family.metric (T : Real)) 0 0 → Real,
              IsConjGalerkinSubseq (I := I) (M := M) S T h u0 V phi ulim ∧
              DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
                (RealTimeInterval.closed 0 h hh.le)
                (reverseFamily (I := I) (M := M)
                  (flowG (I := I) S) (T : Real))
                (fun s x =>
                  (conjCoeff (I := I) (M := M)
                    S ((T : Real) - s) : M → Real) x)
                (fun s x =>
                  scalarSpecSum (I := I) (M := M)
                    (S.family.metric (T : Real))
                    (fun i r => ulim r i) s x) := by
  classical
  obtain ⟨ρg, hρg, hρgone, hgal⟩ :=
    galerkin_span (I := I) (M := M) S hS hab
  obtain ⟨ρa, hρa, hρaone, hA20⟩ :=
    lapA20_span (I := I) (M := M) S.family.metric hS.smoothMetric hab
  let ρ : Real := min ρg ρa
  have hρ : 0 < ρ := lt_min hρg hρa
  have hρone : ρ ≤ 1 := (min_le_left ρg ρa).trans hρgone
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft u0
  have hhg : h ≤ ρg := hhρ.trans (min_le_left ρg ρa)
  have hha : h ≤ ρa := hhρ.trans (min_le_right ρg ρa)
  obtain ⟨_hregG, hsub⟩ :=
    hgal T hT h hh hhg hleft
  obtain ⟨V, phi, ulim, hlim⟩ := hsub u0
  obtain ⟨hreg, _hcont, _C2, _hbound, hcore⟩ :=
    hA20 T hT h hh hha hleft
  refine ⟨V, phi, ulim, hlim, ?_⟩
  exact gallim_on (I := I) (M := M) hS hh hlim hreg hcore

theorem gallim_unit_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    IsEmpty M ∨
      ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
          ∀ h : Real, ∀ hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
            ∃ u : Real → M → Real,
              DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
                (RealTimeInterval.closed 0 h hh.le)
                (reverseFamily (I := I) (M := M)
                  (flowG (I := I) S) (T : Real))
                (fun s x =>
                  (conjCoeff (I := I) (M := M)
                    S ((T : Real) - s) : M → Real) x)
                u ∧
              (∀ s ∈ Set.Icc (0 : Real) h, ∀ x : M, 0 < u s x) ∧
              ∀ s ∈ Set.Icc (0 : Real) h,
                (∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M)
                  (reverseFamily (I := I) (M := M)
                    (flowG (I := I) S) (T : Real)) s)) = 1 := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact Or.inl hM
  · right
    let _ : Nonempty M := hM
    obtain ⟨ρ, hρ, hρone, hspan⟩ :=
      gallim_span (I := I) (M := M) S hS hab
    refine ⟨ρ, hρ, hρone, ?_⟩
    intro T hT h hh hhρ hleft
    rcases unit_initial_or_empty (I := I) (M := M)
        (S.family.metric (T : Real)) with hEmpty | ⟨u0, hinit, hunit⟩
    · exact (hEmpty.false (Classical.choice hM)).elim
    · obtain ⟨V, phi, ulim, hlim, hpot⟩ :=
        hspan T hT h hh hhρ hleft u0
      let u : Real → M → Real := fun s x =>
        scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
          (fun i r => ulim r i) s x
      have hpos : ∀ s ∈ Set.Icc (0 : Real) h, ∀ x : M, 0 < u s x := by
        simpa only [u] using
          gallim_pos_on (I := I) (M := M) S hS hab T hT hh hleft
            hlim hpot hinit
      have hreg : ∀ s ∈ Set.Icc (0 : Real) h,
          (T : Real) - s ∈ D.regular := by
        intro s hs
        apply hab
        constructor <;> linarith [hs.1, hs.2, hT.1, hT.2]
      have hmass := heatpot_mass_on (I := I) (M := M)
        S hS T hh hpot hreg
      have hmass0 :
          (∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
            (reverseFamily (I := I) (M := M)
              (flowG (I := I) S) (T : Real)) 0)) = 1 := by
        dsimp only [u]
        rw [galerkinLim_initial (I := I) (M := M) hlim]
        simpa only [volumeMeasureFamily, metricFamilyForMeasure,
          riemannianMeasureFamily, reverseFamily, flowG, sub_zero,
          SolutionOn.family_metric] using hunit
      refine ⟨u, ?_, hpos, ?_⟩
      · simpa only [u] using hpot
      · intro s hs
        exact (hmass s hs).trans hmass0

end DifferentialGeometry.PDE.RicciFlow.Entropy

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Galerkin/Span.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Span.lean ======
section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Bundle Filter MeasureTheory Set DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def flowW
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t theta : Real) (v : M → Real) : Real :=
  let g := S.family.metric t
  let f := perelmanPotential (Module.finrank Real E) theta v
  wFunctional (riemannianVolumeMeasure (I := I) (M := M) g)
    (Module.finrank Real E) theta (S.scalar t)
    (fun x => g.inner x
      (gradientFun (I := I) g f x)
      (gradientFun (I := I) g f x)) f

theorem w_span_uniform
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hDim : Module.finrank Real E = 3)
    {a₀ a tauMax : Real} (ha₀a : a₀ < a) :
    ∃ L : Real, ∀ {b : Real}, a ≤ b →
      Set.Icc a₀ b ⊆ D.regular →
      ∀ t ∈ Set.Icc a b,
        ∀ {theta : Real}, 0 < theta → theta + (t - a) < tauMax →
        ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v →
          (∀ x : M, 0 < v x) →
          (∫ x, v x ∂(riemannianVolumeMeasure (I := I) (M := M)
            (S.family.metric t))) = 1 →
          L ≤ flowW (I := I) (M := M) S t theta v := by
  classical
  obtain ⟨L, hL⟩ := w_density_lower (I := I) (M := M)
    (S.family.metric a) hDim tauMax
  refine ⟨L, ?_⟩
  intro b hab hreg
  obtain ⟨rho₀, hrho₀, _hrho₀_one, hspan⟩ :=
    gallim_span (I := I) (M := M) S hS hreg
  let r : Real := min rho₀ (a - a₀)
  have hr : 0 < r := lt_min hrho₀ (sub_pos.mpr ha₀a)
  have hr_rho : r ≤ rho₀ := min_le_left _ _
  have hr_gap : r ≤ a - a₀ := min_le_right _ _
  let delta : Real := r / 2
  have hdelta : 0 < delta := by
    simpa only [delta] using half_pos hr
  have hdelta_r : delta < r := by
    simpa only [delta] using half_lt_self hr
  let Good : Real → Prop := fun t =>
    ∀ theta : Real, 0 < theta → theta + (t - a) < tauMax →
      ∀ v : M → Real, ContMDiff I 𝓘(Real) ∞ v →
        (∀ x : M, 0 < v x) →
        (∫ x, v x ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.family.metric t))) = 1 →
        L ≤ flowW (I := I) (M := M) S t theta v
  have hbase : Good a := by
    dsimp only [Good]
    intro theta htheta hbudget v hv hpos hmass
    have hthetaMax : theta ∈ Set.Ioc (0 : Real) tauMax := by
      constructor
      · exact htheta
      · linarith
    have hbound := hL hthetaMax hv hpos hmass
    have hscalarA : S.scalar a =
        fun x => metricScalarAt (I := I) (M := M) (S.family.metric a) x := by
      funext x
      rw [SolutionOn.scalar_eq_metricTrace]
      rfl
    simpa only [flowW, hDim, hscalarA] using hbound
  have hstep (s t : Real) (hs : s ∈ Set.Icc a b)
      (ht : t ∈ Set.Icc a b) (hst : s ≤ t)
      (hgap : t - s ≤ delta) (hgood : Good s) : Good t := by
    dsimp only [Good] at hgood ⊢
    intro theta htheta hbudget v hv hpos hmass
    by_cases hstEq : s = t
    · subst t
      exact hgood theta htheta hbudget v hv hpos hmass
    have hqpos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst hstEq)
    let T : D.RegularTime :=
      ⟨t, hreg ⟨ha₀a.le.trans ht.1, ht.2⟩⟩
    have hT : (T : Real) ∈ Set.Icc a₀ b :=
      ⟨ha₀a.le.trans ht.1, ht.2⟩
    have hleft : a₀ ≤ (T : Real) - r := by
      change a₀ ≤ t - r
      linarith [ht.1, hr_gap]
    let zeta : C^∞⟮I, M; Real⟯ := ⟨v, hv⟩
    let u₀ : SmoothCcTensor (S.family.metric (T : Real)) 0 0 :=
      scalarCc (I := I) (M := M) (S.family.metric (T : Real)) zeta
    have hu₀ :
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u₀.toSection = v := by
      change TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (scalarCc (I := I) (M := M) (S.family.metric (T : Real)) zeta).toSection =
        (zeta : M → Real)
      exact scalar0_scalarCc (I := I) (M := M)
        (S.family.metric (T : Real)) zeta
    obtain ⟨V, phi, ulim, hlim, hpot⟩ :=
      hspan T hT r hr hr_rho hleft u₀
    let u : Real → M → Real := fun q x =>
      scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
        (fun i z => ulim z i) q x
    have hinit : ∀ x : M,
        0 < TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          u₀.toSection x := by
      intro x
      rw [hu₀]
      exact hpos x
    have hposPath : ∀ q ∈ Set.Icc (0 : Real) r, ∀ x : M, 0 < u q x := by
      simpa only [u] using
        gallim_pos_on (I := I) (M := M) S hS hreg T hT hr hleft
          hlim hpot hinit
    have href : ∀ q ∈ Set.Icc (0 : Real) r,
        (T : Real) - q ∈ D.regular := by
      intro q hq
      apply hreg
      constructor <;> linarith [hq.1, hq.2, hT.1, hT.2, hleft]
    have hmassPath := heatpot_mass_on (I := I) (M := M)
      S hS T hr hpot href
    let q : Real := t - s
    have hqIcc : q ∈ Set.Icc (0 : Real) r := by
      constructor
      · exact hqpos.le
      · exact hgap.trans hdelta_r.le
    have hqIco : q ∈ Set.Ico (0 : Real) r :=
      ⟨hqpos.le, hgap.trans_lt hdelta_r⟩
    have htq : (T : Real) - q = s := by
      dsimp only [T, q]
      ring
    have hu0eq : u 0 = v := by
      dsimp only [u]
      rw [galerkinLim_initial (I := I) (M := M) hlim]
      exact hu₀
    have hmass0 :
        (∫ x, u 0 x ∂(volumeMeasureFamily (I := I) (M := M)
          (reverseFamily (I := I) (M := M)
            (flowG (I := I) S) (T : Real)) 0)) = 1 := by
      rw [hu0eq]
      simpa only [volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, reverseFamily, flowG, sub_zero,
        SolutionOn.family_metric] using hmass
    have hmassq :
        (∫ x, u q x ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.family.metric s))) = 1 := by
      have hm := (hmassPath q hqIcc).trans hmass0
      simpa only [volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, reverseFamily, flowG, htq,
        SolutionOn.family_metric] using hm
    have hsmoothq : ContMDiff I 𝓘(Real) ∞ (u q) := by
      exact hpot.sliceSmooth q hqIcc
    have hposq : ∀ x : M, 0 < u q x := hposPath q hqIcc
    have hthetaq : 0 < theta + q := add_pos_of_pos_of_nonneg htheta hqIco.1
    have hbudgetq : theta + q + (s - a) < tauMax := by
      have hqeq : q = t - s := rfl
      rw [hqeq]
      linarith
    have hlower : L ≤ flowW (I := I) (M := M) S s (theta + q) (u q) :=
      hgood (theta + q) hthetaq hbudgetq (u q) hsmoothq hposq hmassq
    have hW := gallim_w_lt (I := I) (M := M)
      hS hr hlim hpot href htheta hposPath q hqIco
    have hWflow :
        flowW (I := I) (M := M) S s (theta + q) (u q) ≤
          flowW (I := I) (M := M) S t theta v := by
      let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) (T : Real)
      have hGq : G.metric q = S.family.metric s := by
        change S.family.metric ((T : Real) - q) = S.family.metric s
        rw [htq]
      have hG0 : G.metric 0 = S.family.metric t := by
        change S.family.metric ((T : Real) - 0) = S.family.metric t
        rw [sub_zero, show (T : Real) = t from rfl]
      have hscalar0 : (fun x => S.scalar (T : Real) x) = S.scalar t := by
        rw [show (T : Real) = t from rfl]
      have hu0fun :
          (fun x => scalarSpecSum (I := I) (M := M) (S.family.metric (T : Real))
            (fun i z => ulim z i) 0 x) = v := hu0eq
      dsimp only [flowW, u]
      rw [hDim] at hW ⊢
      simpa only [G, hGq, hG0, volumeMeasureFamily, metricFamilyForMeasure,
        riemannianMeasureFamily, add_zero, sub_zero, htq, hscalar0, hu0fun] using hW
    exact hlower.trans hWflow
  have hgrid : ∀ n : Nat, ∀ t ∈ Set.Icc a b,
      t ≤ a + (n : Real) * delta → Good t := by
    intro n
    induction n with
    | zero =>
        intro t ht hta
        have hta' : t = a := by
          norm_num at hta
          exact le_antisymm hta ht.1
        subst t
        exact hbase
    | succ n ih =>
        intro t ht htn
        let s : Real := max a (t - delta)
        have hsA : a ≤ s := le_max_left _ _
        have hst : s ≤ t := by
          apply max_le ht.1
          linarith [hdelta.le]
        have hsB : s ≤ b := hst.trans ht.2
        have hsn : s ≤ a + (n : Real) * delta := by
          apply max_le
          · have hn0 : 0 ≤ (n : Real) * delta :=
              mul_nonneg (Nat.cast_nonneg n) hdelta.le
            linarith
          · norm_num [Nat.cast_succ] at htn ⊢
            linarith
        have hgap : t - s ≤ delta := by
          have hsLower : t - delta ≤ s := le_max_right _ _
          linarith
        exact hstep s t ⟨hsA, hsB⟩ ht hst hgap (ih s ⟨hsA, hsB⟩ hsn)
  obtain ⟨N : Nat, hN⟩ := exists_nat_gt ((b - a) / delta)
  have hcover : b ≤ a + (N : Real) * delta := by
    have hmul : b - a < (N : Real) * delta :=
      (div_lt_iff₀ hdelta).mp hN
    linarith
  intro t ht theta htheta hbudget v hv hpos hmass
  have hgood := hgrid N t ht (ht.2.trans hcover)
  exact hgood theta htheta hbudget v hv hpos hmass

theorem w_span
    [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [BoundarylessManifold I M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hDim : Module.finrank Real E = 3)
    {a₀ a b tauMax : Real} (ha₀a : a₀ < a) (hab : a ≤ b)
    (hreg : Set.Icc a₀ b ⊆ D.regular) :
    ∃ L : Real, ∀ t ∈ Set.Icc a b,
      ∀ {theta : Real}, 0 < theta → theta + (t - a) < tauMax →
      ∀ {v : M → Real}, ContMDiff I 𝓘(Real) ∞ v →
        (∀ x : M, 0 < v x) →
        (∫ x, v x ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.family.metric t))) = 1 →
        L ≤ flowW (I := I) (M := M) S t theta v := by
  obtain ⟨L, hL⟩ := w_span_uniform (I := I) (M := M)
    (tauMax := tauMax) S hS hDim ha₀a
  exact ⟨L, hL (b := b) hab hreg⟩

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Span.lean ======
