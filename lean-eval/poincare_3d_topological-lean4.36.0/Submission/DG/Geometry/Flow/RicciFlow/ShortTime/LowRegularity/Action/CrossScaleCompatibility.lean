-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nonautonomous/L2/Realization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/Actions.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CrossScaleCompatibility.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.Basic
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification
import Submission.DG.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceEnergy
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.CrossEstimate
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.FirstOrder
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Pairing
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.SecondOrder
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.PrincipalAction
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.SecondOrder
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.Symmetry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nonautonomous/L2/Realization.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a T : ℝ}

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem crossRepr_lo
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 1 by linarith) (u.repr t) = u.lowRegularity.toFun t := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorHsInclusion_coeff_apply, u.repr_coeff hT ht]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem crossRepr_hi_ae
    (u : CrossScaleField (I := I) (M := M) g r s a T)
    (hT : 0 < T) :
    (fun t => u.repr t) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (u.highRegularity t) := by
  filter_upwards [u.ae_coeffFun_eq_hiL2,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t hcoeff ht
  refine TensorHs.ext ?_
  funext i
  rw [u.repr_coeff hT ht, tensorHsInclusion_coeff_apply]
  exact hcoeff i

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem nonautL2_realize
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (A2 : ℝ → TensorHs (I := I) (M := M) g r s (a + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs (I := I) (M := M) g r s (a + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g r s a)
    (hA1 : MemLp A1 2 (timeMeasure T))
    (f0 : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g r s (a - 1)) T)
    (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
      (g := g) (r := r) (s := s) a T)
    (fHi : timeL2 (TensorHs (I := I) (M := M) g r s a) T)
    (hduh : uHi = maximalRegularityDuhamelMap (I := I) (M := M)
      a hT 0 fHi)
    (hfixed : fHi =
      nonautL2Map (I := I) (M := M)
          hT hT1 hcompact A2 hA2 C2 hC2 A1 hA1 fHi + f0)
    (htrace : timeH1.trace0 _ T uHi =
      (0 : TensorHs (I := I) (M := M) g r s a))
    (hpde : timeH1.timeDeriv _ T uHi =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi) +
        (timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) +
          a1L2Term (I := I) (M := M)
            hT hT1 hcompact A1 hA1 fHi +
          f0))
    (hforce : timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) fHi = fLo)
    (hfield : timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0 fLo) :
    ∃ u : CrossScaleField (I := I) (M := M) g r s a T,
      u.lowRegularity = uHi ∧
      u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M)
        a hT 0 fHi ∧
      timeH1.trace0 _ T u.lowRegularity =
        (0 : TensorHs (I := I) (M := M) g r s a) ∧
      timeH1.timeDeriv _ T u.lowRegularity =
        timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi ∧
      timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) fHi = fLo ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t) =
          (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t) ∧
      u.repr 0 = (0 : TensorHs (I := I) (M := M) g r s (a + 1)) ∧
      ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a ≤ a + 1 by linarith) (u.repr t) =
          u.lowRegularity.toFun t) ∧
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 1 by linarith) (u.repr t)) =ᵐ[timeMeasure T]
          fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (a - 1) hT 0 fLo t := by
  have hlink :
      timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi) =
        timeH1.toTimeL2 (TensorHs (I := I) (M := M) g r s a) T uHi := by
    have h := duhamelField_pin (I := I) (M := M)
      hT hcompact
        (0 : TensorHs (I := I) (M := M) g r s (a + 2)) fHi
    rwa [← hduh] at h
  let u : CrossScaleField (I := I) (M := M) g r s a T :=
    strongCross (I := I) (M := M)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        a hT 0 fHi) uHi hlink
  have hlo : u.lowRegularity = uHi := rfl
  have hhi : u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M)
      a hT 0 fHi := rfl
  have htrace' : timeH1.trace0 _ T u.lowRegularity =
      (0 : TensorHs (I := I) (M := M) g r s a) := by
    simpa only [hlo] using htrace
  have hpde' : timeH1.timeDeriv _ T u.lowRegularity =
      timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi := by
    calc
      timeH1.timeDeriv _ T u.lowRegularity =
          timeH1.timeDeriv _ T uHi := by rw [hlo]
      _ = timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) +
          (timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                a hT 0 fHi) +
            a1L2Term (I := I) (M := M)
              hT hT1 hcompact A1 hA1 fHi +
            f0) := hpde
      _ = timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) + fHi :=
        congrArg
          (fun z => timeScaleLaplacian (I := I) (M := M) a
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              a hT 0 fHi) + z)
          hfixed.symm
      _ = timeScaleLaplacian (I := I) (M := M) a u.highRegularity + fHi := by
        rw [hhi]
  have hzero : u.repr 0 =
      (0 : TensorHs (I := I) (M := M) g r s (a + 1)) := by
    have hinit : u.lowRegularity.initial =
        (0 : TensorHs (I := I) (M := M) g r s a) := by
      simpa only [timeH1.trace0_apply] using htrace'
    refine TensorHs.ext ?_
    funext i
    rw [u.repr_coeff hT ⟨le_rfl, hT.le⟩,
      CrossScaleField.coeffFun, timeH1.toFun_zero, hinit,
      TensorHs.zero_coeff, TensorHs.zero_coeff]
  have hrepr_hi := crossRepr_hi_ae (I := I) (M := M) u hT
  have hincl :
      ⇑(timeL2Inclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi)) =ᵐ[timeMeasure T]
      fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t) :=
    (tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show (a - 1) + 2 ≤ a + 2 by linarith)).coeFn_compLpL
        (p := 2) (μ := timeMeasure T)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi)
  have hfield_coe :
      (fun t => tensorHsInclusion (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (show (a - 1) + 2 ≤ a + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            a hT 0 fHi t)) =ᵐ[timeMeasure T]
      fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (a - 1) hT 0 fLo t := by
    refine hincl.symm.trans ?_
    rw [hfield]
  have hlow_link := solutionField_toFun_ae (I := I) (M := M)
    (a := a - 1) hT hcompact
      (0 : TensorHs (I := I) (M := M) g r s ((a - 1) + 2)) fLo
  have hcarrier_ae :
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t)) =ᵐ[timeMeasure T]
          fun t => (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t := by
    filter_upwards [u.link, hfield_coe, hlow_link] with t hu hf hl
    refine TensorHs.ext ?_
    funext i
    rw [tensorHsInclusion_coeff_apply]
    have huc := congrArg (fun z => z.coeff i) hu
    change
      ((tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) (u.highRegularity t)).coeff i) =
          (u.lowRegularity.toFun t).coeff i at huc
    rw [tensorHsInclusion_coeff_apply, hhi] at huc
    have hfc := congrArg (fun z => z.coeff i) hf
    change
      ((tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t)).coeff i) =
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t).coeff i at hfc
    rw [tensorHsInclusion_coeff_apply] at hfc
    have hlc := congrArg (fun z => z.coeff i) hl
    change
      ((tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ (a - 1) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t)).coeff i) =
        ((maximalRegularityDuhamelMap (I := I) (M := M)
          (a - 1) hT 0 fLo).toFun t).coeff i at hlc
    rw [tensorHsInclusion_coeff_apply] at hlc
    exact huc.symm.trans (hfc.trans hlc)
  have hleft_cont : ContinuousOn
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t))
      (Icc (0 : ℝ) T) :=
    (tensorHsInclusion (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (show a - 1 ≤ a by linarith)).continuous.comp_continuousOn
        u.lowRegularity.continuousOn_toFun
  have hright_cont : ContinuousOn
      (fun t => (maximalRegularityDuhamelMap (I := I) (M := M)
        (a - 1) hT 0 fLo).toFun t) (Icc (0 : ℝ) T) :=
    (maximalRegularityDuhamelMap (I := I) (M := M)
      (a - 1) hT 0 fLo).continuousOn_toFun
  have hregular : Icc (0 : ℝ) T ⊆ closure (interior (Icc (0 : ℝ) T)) := by
    rw [interior_Icc, closure_Ioo (ne_of_lt hT)]
  have hcarrier_on :
      ∀ t ∈ Icc (0 : ℝ) T,
        tensorHsInclusion (I := I) (M := M)
            (g := g) (r := r) (s := s)
            (show a - 1 ≤ a by linarith) (u.lowRegularity.toFun t) =
          (maximalRegularityDuhamelMap (I := I) (M := M)
            (a - 1) hT 0 fLo).toFun t :=
    MeasureTheory.Measure.eqOn_of_ae_eq
      hcarrier_ae hleft_cont hright_cont hregular
  have hrepr_lo :
      (fun t => tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 1 by linarith) (u.repr t)) =ᵐ[timeMeasure T]
          fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (a - 1) hT 0 fLo t := by
    filter_upwards [hrepr_hi, hfield_coe] with t hrepr hlow
    refine TensorHs.ext ?_
    funext i
    rw [tensorHsInclusion_coeff_apply, hrepr,
      tensorHsInclusion_coeff_apply]
    have hc := congrArg (fun z => z.coeff i) hlow
    change
      ((tensorHsInclusion (I := I) (M := M)
        (g := g) (r := r) (s := s)
        (show (a - 1) + 2 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT 0 fHi t)).coeff i) =
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a - 1) hT 0 fLo t).coeff i at hc
    rw [tensorHsInclusion_coeff_apply] at hc
    rw [hhi]
    exact hc
  refine ⟨u, hlo, hhi, htrace', hpde', hforce, hcarrier_on, hzero,
    u.continuousOn_normSq_repr hT, ?_, hrepr_lo⟩
  intro t ht
  exact crossRepr_lo (I := I) (M := M) u hT ht

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Nonautonomous/L2/Realization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/Actions.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev metricH1 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev metricH4 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)

private abbrev solutionH3 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)

private abbrev opH3 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)

private abbrev a1Op (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev a2Op (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev a1LoOp (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev a2LoOp (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev pLoOp (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
    TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)

private abbrev solutionToOpH3 (g : SmoothRiemannianMetric I M) :
    solutionH3 (I := I) (M := M) g ≃ₗᵢ[ℝ] opH3 (I := I) (M := M) g :=
  tensorHsCongr (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)

def lowRegularityFirstOrderActionTime
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t => lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t))

theorem lowRegularityFirstOrderActionTime_memLp
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hlin : ∀ v : opH3 (I := I) (M := M) g,
      ‖show a1Op (I := I) (M := M) g from
        lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ Φ * (1 + ‖v‖))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
        (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
        (timeMeasure T) ∧
      (∀ᵐ t ∂timeMeasure T,
        ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
          Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : solutionH3 (I := I) (M := M) g) f t‖)) ∧
      MemLp (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f) 2
        (timeMeasure T) := by
  have hufield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t) (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hiso : AEStronglyMeasurable
      (fun t => solutionToOpH3 (I := I) (M := M) g
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)) (timeMeasure T) :=
    (LinearIsometry.toContinuousLinearMap
      (solutionToOpH3 (I := I) (M := M) g).toLinearIsometry).continuous
        |>.comp_aestronglyMeasurable hufield
  have hmeas : AEStronglyMeasurable
      (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hiso
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t‖) := by
    refine Eventually.of_forall fun t => ?_
    have h := hlin (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t))
    rwa [LinearIsometryEquiv.norm_map] at h
  have haffine : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t‖ := by
    filter_upwards [hbound] with t ht
    calc
      _ ≤ Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : solutionH3 (I := I) (M := M) g) f t‖) := ht
      _ = Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : solutionH3 (I := I) (M := M) g) f t‖ := by ring
  obtain ⟨hmem, -⟩ :=
    memLp_clm_affine (T := T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f)
      (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      hmeas hΦ hΦ haffine
  exact ⟨hmeas, hbound, hmem⟩

private theorem coreLip
    {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {D : Set X} {C : ℝ} (hC : 0 ≤ C) (F : D → Y)
    (hF : ∀ x y : D, ‖F x - F y‖ ≤ C * ‖(x : X) - (y : X)‖) :
    LipschitzWith ⟨C, hC⟩ F := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcoe : ((⟨C, hC⟩ : NNReal) : ℝ) = C := rfl
  calc
    dist (F x) (F y) = ‖F x - F y‖ := dist_eq_norm _ _
    _ ≤ C * ‖(x : X) - (y : X)‖ := hF x y
    _ = ((⟨C, hC⟩ : NNReal) : ℝ) * ‖(x : X) - (y : X)‖ :=
      congrArg (fun a : ℝ => a * ‖(x : X) - (y : X)‖) hcoe.symm
    _ = ((⟨C, hC⟩ : NNReal) : ℝ) * dist x y := by
      rw [Subtype.dist_eq, dist_eq_norm]

private theorem highCorePair {Y : Type*} [SeminormedAddCommGroup Y]
    (g : SmoothRiemannianMetric I M) {C : ℝ}
    (F : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g → Y)
    (c : SmoothCcTensor g 0 2 → Y)
    (hval : ∀ T : SmoothCcTensor g 0 2,
      F ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ = c T)
    (hpair : ∀ T U : SmoothCcTensor g 0 2,
      ‖c T - c U‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (x y : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g) :
    ‖F x - F y‖ ≤
      C * ‖(x : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)) -
        (y : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))‖ := by
  obtain ⟨T, hT⟩ := x.property
  obtain ⟨U, hU⟩ := y.property
  have hx : x = ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :=
    Subtype.ext hT.symm
  have hy : y = ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U, ⟨U, rfl⟩⟩ :=
    Subtype.ext hU.symm
  rw [hx, hy, hval, hval, ← map_sub]
  simpa only [ccToHsLin_apply] using hpair T U

theorem lowerScaleFirstOrderAction_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖) :
    LipschitzWith ⟨C, hC⟩
        (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) ∧
      LipschitzWith ⟨C, hC⟩
        (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) ∧
      (∀ T : SmoothCcTensor g 0 2,
        lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
            (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)) ∧
      (∀ T : SmoothCcTensor g 0 2,
        lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
            (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)) ∧
      (∀ v : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ 2 by norm_num)).comp
              (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) =
          (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (2 : ℝ) ≤ 3 by norm_num))) := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  let FHi : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g →
      a1Op (I := I) (M := M) g :=
    LowerScaleTime.firstOrderActionThirdToSecondOrderOnDenseCore (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
  let FLo : LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g →
      a1LoOp (I := I) (M := M) g :=
    LowerScaleTime.firstOrderActionSecondToFirstOrderOnDenseCore (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
  have hFHi : LipschitzWith ⟨C, hC⟩ FHi :=
    coreLip hC FHi
      (highCorePair (I := I) (M := M) g FHi _
        (LowerScaleTime.firstOrderActionThirdToSecondOrderOnDenseCore_apply (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal) hHiPair)
  have hFLo : LipschitzWith ⟨C, hC⟩ FLo :=
    coreLip hC FLo
      (highCorePair (I := I) (M := M) g FLo _
        (LowerScaleTime.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal) hLoPair)
  have hlipHi : LipschitzWith ⟨C, hC⟩
      (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) :=
    dense_lipschitz (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
      FHi hFHi
  have hlipLo : LipschitzWith ⟨C, hC⟩
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) :=
    dense_lipschitz (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
      FLo hFLo
  have hcoreHi : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
          (I := I) (M := M) := by
    intro T
    have hext :=
      (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)).extend_eq
        hFHi.continuous
        (⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :
          LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g)
    exact hext.trans
      (LowerScaleTime.firstOrderActionThirdToSecondOrderOnDenseCore_apply (I := I) (M := M)
        g hρ.le hδ0 hδ_le hreal T)
  have hcoreLo : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
          (I := I) (M := M) := by
    intro T
    have hext :=
      (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)).extend_eq
        hFLo.continuous
        (⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :
          LowerScaleTime.ThirdOrderDenseCore (I := I) (M := M) g)
    exact hext.trans
      (LowerScaleTime.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
        g hρ.le hδ0 hδ_le hreal T)
  refine ⟨hlipHi, hlipLo, hcoreHi, hcoreLo, ?_⟩
  obtain ⟨CP, K, hCP, hK, hpair⟩ :=
    radialFirstOrderAction_pairing_bound (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal
  have hleft : Continuous fun v : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk hlipHi.continuous)
  have hright : Continuous fun v : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ 3 by norm_num)) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (hlipLo.continuous.prodMk continuous_const)
  intro v
  refine hdense.induction_on v (isClosed_eq hleft hright) ?_
  intro T
  rw [hcoreHi T, hcoreLo T]
  exact (hpair T).2.2

theorem lowerScaleFirstOrderAction_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (v : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)) :
    (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) =
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
        (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ 3 by norm_num)) :=
  (lowerScaleFirstOrderAction_lipschitz (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal hC
    hHiPair hLoPair).2.2.2.2 v

def lowRegularityFirstOrderActionLowerScaleTime
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t => lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t))

theorem lowRegularityFirstOrderActionTime_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T) :
    ∀ t : ℝ,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ 2 by norm_num)).comp
            (lowRegularityFirstOrderActionTime (I := I) (M := M)
              g hρ.le hδ0 hδ_le hreal hT f t) =
        (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal hT f t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num)) :=
  fun _ =>
    lowerScaleFirstOrderAction_extensions_commute (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal hC
      hHiPair hLoPair _

theorem lowRegularityFirstOrderActionLowerScaleTime_memLp
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hlin : ∀ v : opH3 (I := I) (M := M) g,
      ‖show a1LoOp (I := I) (M := M) g from
        lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ Φ * (1 + ‖v‖))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
        (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
        (timeMeasure T) ∧
      MemLp (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f) 2
        (timeMeasure T) := by
  have hufield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t) (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hiso : AEStronglyMeasurable
      (fun t => solutionToOpH3 (I := I) (M := M) g
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)) (timeMeasure T) :=
    (LinearIsometry.toContinuousLinearMap
      (solutionToOpH3 (I := I) (M := M) g).toLinearIsometry).continuous
        |>.comp_aestronglyMeasurable hufield
  have hmeas : AEStronglyMeasurable
      (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hiso
  have haffine : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t‖ := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h := hlin (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f t))
    rw [LinearIsometryEquiv.norm_map] at h
    calc
      _ ≤ Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : solutionH3 (I := I) (M := M) g) f t‖) := h
      _ = Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : solutionH3 (I := I) (M := M) g) f t‖ := by ring
  obtain ⟨hmem, -⟩ :=
    memLp_clm_affine (T := T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : solutionH3 (I := I) (M := M) g) f)
      (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      hmeas hΦ hΦ haffine
  exact ⟨hmeas, hmem⟩

def lowRegularitySecondOrderActionTotal
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T R : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t =>
    lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t +
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)

private theorem a2Hi_total_le
    (g : SmoothRiemannianMetric I M) {ρ δ c : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    (hcore : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionFourthToSecondOrder
          (I := I) (M := M))
    (hbd : ∀ S : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionFourthToSecondOrder
        (I := I) (M := M)‖ ≤ c)
    (v : metricH2 (I := I) (M := M) g) :
    ‖show a2Op (I := I) (M := M) g from
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ c := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  have hclosed : IsClosed {w : metricH2 (I := I) (M := M) g |
      ‖show a2Op (I := I) (M := M) g from
        lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal w‖ ≤ c} :=
    isClosed_le
      (Continuous.comp
        (continuous_norm (E := a2Op (I := I) (M := M) g)) hcont)
      continuous_const
  refine hdense.induction_on v hclosed ?_
  intro S
  have h := hbd S
  rw [← hcore S] at h
  exact h

private theorem a2Lo_total_le
    (g : SmoothRiemannianMetric I M) {ρ δ c : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    (hcore : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M))
    (hbd : ∀ S : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionThirdToFirstOrder
        (I := I) (M := M)‖ ≤ c)
    (v : metricH2 (I := I) (M := M) g) :
    ‖show a2LoOp (I := I) (M := M) g from
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ c := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  have hclosed : IsClosed {w : metricH2 (I := I) (M := M) g |
      ‖show a2LoOp (I := I) (M := M) g from
        lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal w‖ ≤ c} :=
    isClosed_le
      (Continuous.comp
        (continuous_norm (E := a2LoOp (I := I) (M := M) g)) hcont)
      continuous_const
  refine hdense.induction_on v hclosed ?_
  intro S
  have h := hbd S
  rw [← hcore S] at h
  exact h

theorem lowerScaleSecondOrderAction_small
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ),
        Continuous (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          Continuous (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            ‖show a2Op (I := I) (M := M) g from
              lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            ‖show a2LoOp (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) ≤ 2 by norm_num)).comp
                  (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v) =
              (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v).comp
                (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρL, CL, hρL, hρL_le, hlipdata⟩ :=
    radialSecondOrderAction_lipschitz (I := I) (M := M) hDim g hρ₀ hδ0 hδ_le hreal
  have hrealL : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρL →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans hρL_le)
  obtain ⟨ρA, CA, hρA, hρA_le, hCA, hpairdata⟩ :=
    radialSecondOrderAction_pairing_bound (I := I) (M := M) hDim g hρL hδ0 hδ_le hrealL
  refine ⟨ρA, CA, hρA, hρA_le.trans hρL_le, hCA, ?_⟩
  intro hρ0 hreal'
  obtain ⟨hlip, hlipLo, hcore, hcoreLo, hsq⟩ := hlipdata (r := ρA) hρ0 hρA_le
  refine ⟨hlip.continuous, hlipLo.continuous, fun v => ?_, fun v => ?_, hsq⟩
  · exact a2Hi_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlip.continuous hcore (fun S => (hpairdata S hρ0 hρA_le).1) v
  · exact a2Lo_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlipLo.continuous hcoreLo (fun S => (hpairdata S hρ0 hρA_le).2.1) v

theorem lowerScaleSecondOrderAction_norm_lt_one
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧ C * ρ < 1 ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ),
        Continuous (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          Continuous (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            ‖show a2Op (I := I) (M := M) g from
              lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            ‖show a2LoOp (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : metricH2 (I := I) (M := M) g,
            (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) ≤ 2 by norm_num)).comp
                  (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v) =
              (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v).comp
                (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρL, CL, hρL, hρL_le, hlipdata⟩ :=
    radialSecondOrderAction_lipschitz (I := I) (M := M) hDim g hρ₀ hδ0 hδ_le hreal
  have hrealL : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρL →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans hρL_le)
  obtain ⟨ρA, CA, hρA_le, hρA, hCA, hpairdata⟩ :=
    radialSecondOrderAction_pairing_bound_on_radius (I := I) (M := M) hDim g hρL hδ0 hδ_le hrealL
  let ρ : ℝ := min ρA (1 / (CA + 1))
  have hden : 0 < CA + 1 := by linarith only [hCA]
  have hρ : 0 < ρ := lt_min hρA (one_div_pos.mpr hden)
  have hρA' : ρ ≤ ρA := min_le_left _ _
  have hρL' : ρ ≤ ρL := hρA'.trans hρA_le
  have hρ₀' : ρ ≤ ρ₀ := hρL'.trans hρL_le
  have hρcap : ρ ≤ 1 / (CA + 1) := min_le_right _ _
  have hsmall : CA * ρ < 1 := by
    calc
      CA * ρ ≤ CA * (1 / (CA + 1)) := mul_le_mul_of_nonneg_left hρcap hCA
      _ = CA / (CA + 1) := by ring
      _ < 1 := (div_lt_one hden).2 (by linarith only [hCA])
  refine ⟨ρ, CA, hρ, hρ₀', hCA, hsmall, ?_⟩
  intro hρ0 hreal'
  obtain ⟨hlip, hlipLo, hcore, hcoreLo, hsq⟩ :=
    hlipdata (r := ρ) hρ0 hρL'
  refine ⟨hlip.continuous, hlipLo.continuous, fun v => ?_, fun v => ?_, hsq⟩
  · exact a2Hi_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlip.continuous hcore (fun S => (hpairdata hρ0 hρA' S).1) v
  · exact a2Lo_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlipLo.continuous hcoreLo (fun S => (hpairdata hρ0 hρA' S).2.1) v

theorem lowRegularitySecondOrderActionTotal_measurable_and_bounded
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ)
        {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (metricH1 (I := I) (M := M) g) T)
          (hball : ∀ᵐ t ∂timeMeasure T,
            ‖tensorHsInclusion (I := I) (M := M)
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                (1 : ℝ) hT
                (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionTotal (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularitySecondOrderActionTotal (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤ C * ρ) := by
  obtain ⟨ρP, CP, hρP, hdataP⟩ :=
    lowRegularityPrincipalSecondOrderActionTime_measurable_bounded_and_ae_eq (I := I) (M := M) hDim g
  have hρ₁ : 0 < min ρ₀ ρP := lt_min hρ₀ hρP
  have hreal₁ : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ min ρ₀ ρP →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans (min_le_left _ _))
  obtain ⟨ρ, CA, hρ, hρ_le₁, hCA, hA2⟩ :=
    lowerScaleSecondOrderAction_small (I := I) (M := M) hDim g hρ₁ hδ0 hδ_le hreal₁
  refine ⟨ρ, (CP : ℝ) + CA, hρ, hρ_le₁.trans (min_le_left _ _),
    add_nonneg CP.coe_nonneg hCA, ?_⟩
  intro hρ0 hreal' R hR hRρ T hT f hball
  obtain ⟨hcont, -, hsmall, -, -⟩ := hA2 hρ0 hreal'
  obtain ⟨hmeasP, hboundP, -⟩ :=
    hdataP hR (hRρ.trans (hρ_le₁.trans (min_le_right _ _))) hT f hball
  have hstate : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball))
  refine ⟨hmeasP.add hstate, ?_⟩
  filter_upwards [hboundP] with t ht
  have ht' : ‖show a2Op (I := I) (M := M) g from
      lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t‖ ≤ (CP : ℝ) * R := ht
  calc
    ‖lowRegularitySecondOrderActionTotal (I := I) (M := M)
        g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤
        ‖show a2Op (I := I) (M := M) g from
            lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t‖ +
          ‖show a2Op (I := I) (M := M) g from
            lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
              (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)‖ :=
      ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ (CP : ℝ) * R + CA * ρ :=
      add_le_add ht'
        (hsmall (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
    _ ≤ (CP : ℝ) * ρ + CA * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hRρ CP.coe_nonneg) le_rfl
    _ = ((CP : ℝ) + CA) * ρ := by ring

def lowRegularitySecondOrderActionLowerScaleTime
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t =>
    (tensorHsCongrL (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp
      (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g
        (aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1)

theorem lowRegularitySecondOrderActionLowerScaleTime_measurable_bounded_and_compatible
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball)
              (timeMeasure T) ∧
            (∀ t : ℝ,
              ‖show a2LoOp (I := I) (M := M) g from
                lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ ≤
                  C * R) ∧
            (∀ t : ℝ,
              (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (1 : ℝ) ≤ 2 by norm_num)).comp
                    (lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t) =
                (lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t).comp
                  (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρc, hρc, hcomm⟩ := lowRegularityPrincipalOperators_commute (I := I) (M := M) hDim g
  obtain ⟨ρn, C42, C31, hρn, hC42, hC31, hnorm⟩ :=
    lowRegularityPrincipalOperators_pairing_bound (I := I) (M := M) hDim g
  obtain ⟨ρk, hρk, hcontOn⟩ := lowRegularityPrincipalOperatorH1_continuousOn (I := I) (M := M) hDim g
  refine ⟨min ρc (min ρn ρk), C31, lt_min hρc (lt_min hρn hρk), hC31, ?_⟩
  intro R hR hRρ T hT f hball
  have hRc : R ≤ ρc := hRρ.trans (min_le_left _ _)
  have hRn : R ≤ ρn :=
    hRρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRk : R ≤ ρk :=
    hRρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem : ∀ᵐ t ∂timeMeasure T,
      lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t ∈
        principalOperatorDomainBall (I := I) (M := M) g R := by
    simpa only [principalOperatorDomainBall, Set.mem_ofPred_eq] using
      lowRegularityState_ae_le (I := I) (M := M) g hT f hR hball
  have hsub : principalOperatorDomainBall (I := I) (M := M) g R ⊆
      {S : TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) | ‖S‖ ≤ ρk} :=
    fun _ hS => le_trans hS hRk
  have hres : Continuous
      (Set.domRestrict (principalOperatorDomainBall (I := I) (M := M) g R)
        (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g)) :=
    (hcontOn.mono hsub).domRestrict
  have hΦ : Continuous fun x : principalOperatorDomainBall (I := I) (M := M) g R =>
      (tensorHsCongrL (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp
        (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g x.1) :=
    (ContinuousLinearMap.compL ℝ
      (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ))
      (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk hres)
  refine ⟨hΦ.comp_aestronglyMeasurable
      (aeSetLift_aesm (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) hmem),
    ?_, ?_⟩
  · intro t
    have hxR : ‖(aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ ≤ R :=
      (aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).2
    have heq : ‖show a2LoOp (I := I) (M := M) g from
          lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ =
        ‖show pLoOp (I := I) (M := M) g from
          lowRegularityPrincipalOperatorH1 (I := I) (M := M) g
            (aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
              (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ :=
      norm_congr_comp (I := I) (M := M) _ _
    rw [heq]
    exact ((hnorm _ (hxR.trans hRn)).2).trans
      (mul_le_mul_of_nonneg_left hxR hC31)
  · intro t
    have hxR : ‖(aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ ≤ R :=
      (aeSetLift (principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).2
    have hsq := hcomm _ (hxR.trans hRc)
    have hstep := congrArg
      (fun L : TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
          TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) =>
        (tensorHsCongrL (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp L) hsq
    simp only [← ContinuousLinearMap.comp_assoc] at hstep
    rw [tensorHsCongrL_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (rfl : (2 : ℝ) = (2 : ℝ))
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num),
      tensorHsCongrL_refl, ContinuousLinearMap.comp_id] at hstep
    exact hstep

def lowRegularitySecondOrderActionTotalLowerScale
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T R : ℝ} (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t =>
    lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t +
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)

theorem lowRegularitySecondOrderActionTotalLowerScale_measurable_bounded_and_compatible
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ)
        {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : solutionH3 (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤ C * ρ) ∧
            (∀ t : ℝ,
              (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (1 : ℝ) ≤ 2 by norm_num)).comp
                    (lowRegularitySecondOrderActionTotal (I := I) (M := M)
                      g hρ0 hδ0 hδ_le hreal' hT f hR hball t) =
                (lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                    g hρ0 hδ0 hδ_le hreal' hT f hR hball t).comp
                  (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρP, CP, hρP, hCP, hdataP⟩ :=
    lowRegularitySecondOrderActionLowerScaleTime_measurable_bounded_and_compatible (I := I) (M := M) hDim g
  have hρ₁ : 0 < min ρ₀ ρP := lt_min hρ₀ hρP
  have hreal₁ : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ min ρ₀ ρP →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans (min_le_left _ _))
  obtain ⟨ρ, CA, hρ, hρ_le₁, hCA, hA2⟩ :=
    lowerScaleSecondOrderAction_small (I := I) (M := M) hDim g hρ₁ hδ0 hδ_le hreal₁
  refine ⟨ρ, CP + CA, hρ, hρ_le₁.trans (min_le_left _ _),
    add_nonneg hCP hCA, ?_⟩
  intro hρ0 hreal' R hR hRρ T hT f hball
  obtain ⟨-, hcontLo, -, hsmallLo, hsqA⟩ := hA2 hρ0 hreal'
  obtain ⟨hmeasP, hboundP, hsqP⟩ :=
    hdataP hR (hRρ.trans (hρ_le₁.trans (min_le_right _ _))) hT f hball
  have hstate : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      (timeMeasure T) :=
    hcontLo.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable
        (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball))
  refine ⟨hmeasP.add hstate, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    calc
      ‖lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤
          ‖show a2LoOp (I := I) (M := M) g from
              lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ +
            ‖show a2LoOp (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
                (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ CP * R + CA * ρ :=
        add_le_add (hboundP t)
          (hsmallLo (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      _ ≤ CP * ρ + CA * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hRρ hCP) le_rfl
      _ = (CP + CA) * ρ := by ring
  · intro t
    have hHi : lowRegularitySecondOrderActionTotal (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t =
        lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t +
          lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
            (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t) := rfl
    have hLo : lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t =
        lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t +
          lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
            (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t) := rfl
    rw [hHi, hLo, ContinuousLinearMap.comp_add, hsqP t,
      hsqA (lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t),
      ← ContinuousLinearMap.add_comp]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Time/Actions.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CrossScaleCompatibility.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_aemeas {g : SmoothRiemannianMetric I M} {p q b T : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hA : AEStronglyMeasurable A (timeMeasure T)) :
    AEStronglyMeasurable
      (fun t => (A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq))
      (timeMeasure T) := by
  cases hpq
  simpa only [tensorHsCongrL_refl, ContinuousLinearMap.comp_id] using hA

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_memLp {g : SmoothRiemannianMetric I M} {p q b T : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hA : MemLp A 2 (timeMeasure T)) :
    MemLp (fun t => (A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq)) 2
      (timeMeasure T) := by
  cases hpq
  simpa only [tensorHsCongrL_refl, ContinuousLinearMap.comp_id] using hA

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_norm_le {g : SmoothRiemannianMetric I M} {p q b T C : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ C) :
    ∀ᵐ t ∂timeMeasure T,
      ‖(A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq)‖ ≤ C := by
  filter_upwards [hC] with t ht
  exact (opNorm_comp_congr_le (I := I) (M := M) hpq (A t)).trans ht

def liftSecondOrderActionToH2 (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T R : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f t)‖ ≤ R) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t =>
    (lowRegularitySecondOrderActionTotal (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f hR hball
      t).comp
      (tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 2 = (4 : ℝ) by norm_num))

theorem liftSecondOrderActionToH2_measurable_and_bounded
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g S) δ)
        {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T)
          (hball : ∀ᵐ t ∂timeMeasure T,
            ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
                (0 : TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2))
                f t)‖ ≤ R),
          AEStronglyMeasurable
              (liftSecondOrderActionToH2 (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' hT f hR
                hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖liftSecondOrderActionToH2 (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' hT f hR
                hball t‖ ≤ C * ρ) := by
  obtain ⟨ρ, C, hρ, hρle, hC, hdata⟩ :=
    lowRegularitySecondOrderActionTotal_measurable_and_bounded (I := I) (M := M) hDim g hρ₀ hδ0 hδ_le hreal
  refine ⟨ρ, C, hρ, hρle, hC, ?_⟩
  intro hρ0 hreal' R hR hRρ T hT f hball
  obtain ⟨hmeas, hbd⟩ := hdata hρ0 hreal' hR hRρ hT f hball
  exact ⟨congrOp_aemeas (I := I) (M := M) _ _ hmeas,
    congrOp_norm_le (I := I) (M := M) _ _ hbd⟩

def liftFirstOrderActionToH2 (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T) :
    ℝ → (TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t =>
    (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t).comp
      (tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 1 = (3 : ℝ) by norm_num))

theorem liftFirstOrderActionToH2_memLp
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hlin : ∀ v : TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
      ‖show TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
          TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) from
        lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ Φ * (1 + ‖v‖))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) T) :
    AEStronglyMeasurable
        (liftFirstOrderActionToH2 (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
        (timeMeasure T) ∧
      MemLp (liftFirstOrderActionToH2 (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f) 2
        (timeMeasure T) := by
  obtain ⟨hmeas, -, hmem⟩ :=
    lowRegularityFirstOrderActionTime_memLp (I := I) (M := M) g hρ hδ0 hδ_le hreal hcont hΦ hlin hT f
  exact ⟨congrOp_aemeas (I := I) (M := M) _ _ hmeas,
    congrOp_memLp (I := I) (M := M) _ _ hmem⟩

omit [BoundarylessManifold I M] in
theorem exists_compatible_cross_scale_field_realization
    {g : SmoothRiemannianMetric I M} {T aLo aHi : ℝ}
    (hlo : aLo = aHi - 1) (hOrd : aLo ≤ aHi)
    (hOrdA1 : aLo + 1 ≤ aHi + 1) (hOrdSt : aLo + 2 ≤ aHi + 2)
    (hOrdUp : aHi ≤ aHi + 1) (hOrdRp : aLo + 2 ≤ aHi + 1)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (A2Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA2Hi : AEStronglyMeasurable A2Hi (timeMeasure T))
    (C2Hi : NNReal) (hC2Hi : ∀ᵐ t ∂timeMeasure T, ‖A2Hi t‖ ≤ (C2Hi : ℝ))
    (A1Hi : ℝ → TensorHs (I := I) (M := M) g 0 2 (aHi + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (hA1Hi : MemLp A1Hi 2 (timeMeasure T))
    (f0Hi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T)
    (hsmallHi : (C2Hi : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Hi.toLp A1Hi‖ < 1)
    (A2Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 2) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA2Lo : AEStronglyMeasurable A2Lo (timeMeasure T))
    (C2Lo : NNReal) (hC2Lo : ∀ᵐ t ∂timeMeasure T, ‖A2Lo t‖ ≤ (C2Lo : ℝ))
    (A1Lo : ℝ → TensorHs (I := I) (M := M) g 0 2 (aLo + 1) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hA1Lo : MemLp A1Lo 2 (timeMeasure T))
    (f0Lo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hsmallLo : (C2Lo : ℝ) * (1 + T) +
      2 * Real.sqrt (1 + T) * ‖hA1Lo.toLp A1Lo‖ < 1)
    (hA2compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A2Hi t) =
        (A2Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdSt))
    (hA1compat : ∀ᵐ t ∂timeMeasure T,
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp (A1Hi t) =
        (A1Lo t).comp
          (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrdA1))
    (hf0 : timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        hOrd f0Hi = f0Lo)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g 0 2 aLo) T)
    (hfLo : fLo =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo fLo + f0Lo) :
    ∃ (uHi : MaximalRegularitySolutionSpace (I := I) (M := M)
        (g := g) (r := 0) (s := 2) aHi T)
      (fHi : timeL2 (TensorHs (I := I) (M := M) g 0 2 aHi) T)
      (u : CrossScaleField (I := I) (M := M) g 0 2 aHi T),
      u.lowRegularity = uHi ∧
        u.highRegularity = maximalRegularityDuhamelSolutionField (I := I) (M := M) aHi hT 0 fHi ∧
        fHi =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi fHi +
            f0Hi ∧
        timeH1.trace0 _ T u.lowRegularity =
          (0 : TensorHs (I := I) (M := M) g 0 2 aHi) ∧
        timeH1.timeDeriv _ T u.lowRegularity =
          timeScaleLaplacian (I := I) (M := M) aHi u.highRegularity + fHi ∧
        timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hOrd fHi = fLo ∧
        (∀ᵐ t ∂timeMeasure T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (fHi t) = fLo t) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrd (u.lowRegularity.toFun t) =
            (maximalRegularityDuhamelMap (I := I) (M := M) aLo hT 0 fLo).toFun t) ∧
        u.repr 0 = (0 : TensorHs (I := I) (M := M) g 0 2 (aHi + 1)) ∧
        ContinuousOn (fun t => ‖u.repr t‖ ^ 2) (Icc (0 : ℝ) T) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              hOrdUp (u.repr t) = u.lowRegularity.toFun t) ∧
        (fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrdRp (u.repr t)) =ᵐ[timeMeasure T]
            fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
              aLo hT 0 fLo t := by
  subst hlo
  obtain ⟨uHi, fHi, huHi, hfHi, htrace, hderiv, hforce, hfield, hforce_ae, -⟩ :=
    exists_compatible_cross_scale_solution (I := I) (M := M) (g := g)
      rfl hOrd hOrdA1 hOrdSt hT hT1
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi hsmallHi
      A2Lo hA2Lo C2Lo hC2Lo A1Lo hA1Lo f0Lo hsmallLo
      hA2compat hA1compat hf0 fLo hfLo
  obtain ⟨u, hulo, huhi, htrace', hpde', -, hcarrier, hzero, hcontsq,
      hreprlo, hreprlow⟩ :=
    nonautL2_realize (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2Hi hA2Hi C2Hi hC2Hi A1Hi hA1Hi f0Hi fLo uHi fHi huHi hfHi htrace
      hderiv hforce hfield
  exact ⟨uHi, fHi, u, hulo, huhi, hfHi, htrace', hpde', hforce, hforce_ae,
    hcarrier, hzero, hcontsq, hreprlo, hreprlow⟩

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_incl_congr (g : SmoothRiemannianMetric I M)
    {a b c d : ℝ} (hac : a = c) (hbd : b = d) (hab : a ≤ b) (hcd : c ≤ d)
    (u : TensorHs (I := I) (M := M) g 0 2 b) :
    ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hcd
        (tensorHsCongr (I := I) (M := M) g 0 2 hbd u)‖ =
      ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hab u‖ := by
  rw [← tensorHsCongr_incl (I := I) (M := M) hac hbd hab hcd u,
    norm_tensorHsCongr]

theorem low_radial_retractions_fix_maximal_regularity_solution
    (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T ρ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal))
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal))
    (hρ : 0 < ρ) (hRρ : R ≤ ρ) (hT : 0 < T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (gforce : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hforce : gforce =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (u t))
    (hball : ∀ᵐ t ∂timeMeasure T,
      maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
          (0 : TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) gforce t ∈
        lowerState (I := I) (M := M) g₀ 1 R) :
    (∀ᵐ t ∂timeMeasure T,
        lowRadialH3 (I := I) (M := M) g₀ ρ
            (tensorHsCongr (I := I) (M := M) g₀ 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                (0 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) gforce t)) =
          tensorHsCongr (I := I) (M := M) g₀ 0 2
            (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) gforce t)) ∧
      (∀ᵐ t ∂timeMeasure T,
        lowRadialHs (I := I) (M := M) g₀ ρ
            (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
              (tensorHsCongr (I := I) (M := M) g₀ 0 2
                (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                  (0 : TensorHs (I := I) (M := M) g₀ 0 2
                    (((1 : ℕ) : ℝ) + 2)) gforce t))) =
          tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
            (tensorHsCongr (I := I) (M := M) g₀ 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
                (0 : TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2)) gforce t))) := by
  have hsymm := duhamel_solution_of_deTurck_remainder_symmetric_h3_ae (I := I) (M := M) g₀ g_bg hR hδ hreal
    hcont hcore (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hT u gforce hforce
  have hballT : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
          (tensorHsCongr (I := I) (M := M) g₀ 0 2
            (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
              (0 : TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) gforce t))‖ ≤ R := by
    filter_upwards [hball] with t ht
    rw [norm_incl_congr (I := I) (M := M) g₀
      (show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num)
      (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
      (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)]
    exact ht
  exact low_radial_retractions_eq_self_almost_everywhere
    (I := I) (M := M) g₀ hρ hRρ hsymm hballT

def deTurckRemainderOnSmoothCoreAt (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ) {R δ : ℝ}
    (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ) :
    smoothCore (I := I) (M := M) g₀ R →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) :=
  fun x => deTurckSmoothN (I := I) (M := M) g₀ g_bg a
    (ccTensor02Symm (I := I) (M := M) g₀ (coreRep g₀ x)) hδ
    (hreal _ (coreSymm_h2 (I := I) (M := M) g₀ x))

theorem deTurckRemainderOnSmoothCoreAt_one (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ) :
    deTurckRemainderOnSmoothCoreAt (I := I) (M := M) g₀ g_bg 1 hδ hreal =
      deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg hδ hreal :=
  rfl

theorem deTurckSmoothN_incl (g₀ g_bg : SmoothRiemannianMetric I M)
    {a b : ℕ} (hab : (a : ℝ) ≤ (b : ℝ)) (S : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ S) δ) :
    tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hab
        (deTurckSmoothN (I := I) (M := M) g₀ g_bg b S hδ_lt hδ) =
      deTurckSmoothN (I := I) (M := M) g₀ g_bg a S hδ_lt hδ := by
  rw [smoothN_eq_embed (I := I) (M := M) g₀ g_bg b S hδ_lt hδ,
    smoothN_eq_embed (I := I) (M := M) g₀ g_bg a S hδ_lt hδ,
    tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀ hab]

theorem coreNAt_incl (g₀ g_bg : SmoothRiemannianMetric I M) {R δ : ℝ}
    {a b : ℕ} (hab : (a : ℝ) ≤ (b : ℝ)) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (x : smoothCore (I := I) (M := M) g₀ R) :
    tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hab
        (deTurckRemainderOnSmoothCoreAt (I := I) (M := M) g₀ g_bg b hδ hreal x) =
      deTurckRemainderOnSmoothCoreAt (I := I) (M := M) g₀ g_bg a hδ hreal x :=
  deTurckSmoothN_incl (I := I) (M := M) g₀ g_bg hab _ hδ _

theorem included_high_order_forcing_eq_deTurck_remainder_ae
    (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T σ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hOrd : ((1 : ℕ) : ℝ) ≤ σ)
    (state : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (fHi : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hincl : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        hOrd (fHi t) = fLo t)
    (hforce : fLo =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (state t)) :
    ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          hOrd (fHi t) =
        deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (state t) := by
  filter_upwards [hincl, hforce] with t h1 h2
  rw [h1, h2]

theorem high_order_forcing_eq_lifted_deTurck_remainder_ae
    (g₀ g_bg : SmoothRiemannianMetric I M) {R δ T σ : ℝ}
    (hR : 0 < R) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ S) δ)
    (hOrd : ((1 : ℕ) : ℝ) ≤ σ)
    (state : ℝ → lowerState (I := I) (M := M) g₀ 1 R)
    (fHi : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (N2 : lowerState (I := I) (M := M) g₀ 1 R →
      TensorHs (I := I) (M := M) g₀ 0 2 σ)
    (hN2 : ∀ v : lowerState (I := I) (M := M) g₀ 1 R,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          hOrd (N2 v) =
        deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal v)
    (hincl : ∀ᵐ t ∂timeMeasure T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        hOrd (fHi t) = fLo t)
    (hforce : fLo =ᵐ[timeMeasure T]
      fun t => deTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hR hδ hreal (state t)) :
    (fun t => fHi t) =ᵐ[timeMeasure T] fun t => N2 (state t) := by
  filter_upwards [included_high_order_forcing_eq_deTurck_remainder_ae (I := I) (M := M) g₀ g_bg hR hδ hreal hOrd
    state fHi fLo hincl hforce] with t ht
  exact tensorHsInclusion_injective (I := I) (M := M) (g := g₀)
    (r := 0) (s := 2) hOrd (ht.trans (hN2 (state t)).symm)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Action/CrossScaleCompatibility.lean ======
